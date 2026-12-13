"""Move the compact stub's fetch rounding past addition, leaving other operations intact."""
from pathlib import Path
from ctypes import CDLL, c_float, POINTER, c_int
import os
import subprocess
import tempfile
import struct

def check(b, message):
    if not b:
        raise ValueError(message)

src = Path("generated/compact0.c")
original = src.read_text()
mutant = original
for a,b in [("static float tl_lutfetch","static double tl_lutfetch"),
            ("return (float)r;", "return r;"),
            ("const float v2 = TL_LUTFETCH", "const double v2 = TL_LUTFETCH")]:
    check(mutant.count(a)==1, a)
    mutant = mutant.replace(a,b)

def evaluate(so):
    f = c_float
    lib = CDLL(str(so))
    lib.lookup_stub.argtypes = [c_int] + [POINTER(f)]*5
    lib.lookup_stub.restype = None
    lib.samples.restype = POINTER(f)
    size = 299594
    n = size+1
    vec = f*n
    u = vec(2.25, *(4-i*2**-22 for i in range(size)))
    out = vec()
    lib.lookup_stub(n,vec(1),u,vec(*([0.5]*n)),lib.samples(),out)
    check(out[0]==6.5, "recording failed")
    return out[1:]

with tempfile.TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    changed = tmp/"late.c"
    changed.write_text(mutant)
    for compiler in os.environ.get("CC_LIST","gcc clang").split():
        for opt in ["-O0","-O3"]:
            runs = []
            for file in (src,changed):
                so = tmp/f"{file.stem}-{compiler}{opt}.so"
                subprocess.run([compiler,"-std=c11",opt,"-ffp-contract=off","-fPIC","-shared",
                                str(file),"-lm","-o",str(so)],check=True)
                runs.append(evaluate(so))
            direct, late = runs
            check(struct.pack(">ff", direct[3], late[3]).hex()=="4103fffe4103fffd", "witness")
            diffs = 0
            for i,(a,b) in enumerate(zip(direct,late)):
                check(b==c_float(8.25-7*i*2**-23).value, i)
                check((a!=b)==(i%16 in (3,13)), i)
                diffs += a!=b
            check(diffs==37449, "count")
            print(compiler,opt,"recording agrees at 6.5, n=3 separates, differences",diffs)
