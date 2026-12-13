"""Independently calculate exact dyadic expectations, then compare binary representations."""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from struct import pack
import ctypes as ct
import csv
import subprocess
import tempfile
import os
import json

def require(condition, context):
    if not condition:
        raise ValueError(context)

root = Path("generated")
base = [0, Q(1, 2), 2, Q(9, 2), 8, 10, 9, 7, 4, 0]
def edit(changes):
    return [changes.get(i, v) for i, v in enumerate(base)]

tables = [base, edit({7: 8, 8: 1})]
tables += [edit({i: x + 1}) for i, x in enumerate(base)]
tables += [edit({1: Q(3, 2), 2: -1}), edit({1: Q(1, 2) + Q(1, 2**26)}),
           edit({1: Q(1, 2) + Q(1, 2**24)})]
points = list(product(range(2), range(33)))
def oracle(t, layer, k):
    j, r = divmod(k, 8)
    lo, hi = 5*layer+j, 5*layer+min(j+1, 4)
    return (8-r)*Q(t[lo])/8 + r*Q(t[hi])/8

def bits64(x):
    return int.from_bytes(pack(">d", x), "big")

f = ct.c_float
ptr = ct.POINTER(f)
def bits32(x):
    return pack(">f", x)

def rounded(x):
    return f(float(x)).value

def run(lib, table):
    lib.samples.restype = ptr
    samples = lib.samples()
    cells = [samples[i] for i in range(10)]
    require(list(map(bits32, cells)) == list(map(bits32, table)), "sample bits")
    lib.lookup_stub.argtypes = [ct.c_int, ptr, ptr, ptr, ptr, ptr]
    lib.lookup_stub.restype = None
    n = len(points)
    array = f*n
    out = array(*([float("nan")]*n))
    lib.lookup_stub(n, array(*(l for l,k in points)), array(*(k/8 for l,k in points)),
                    array(*([0.5]*n)), samples, out)
    result = dict(zip(points, out))
    for p, v in result.items():
        expect = rounded(oracle(cells,*p)) + 0.25
        require(bits32(v) == bits32(expect), (p,v,expect))
    return list(map(bits32,cells)), result

with (root/"lean.csv").open() as fh:
    rows = list(csv.reader(fh))
require(len(rows) == len(tables)*len(points), "Lean count")
lean = [{} for _ in tables]
for (i,p), row in zip(product(range(len(tables)), points),rows):
    v = oracle(tables[i],*p) + Q(1,4)
    require(tuple(map(int,row)) == (i,*p,bits64(v)), ("Lean",i,p))
    lean[i][p] = v

def sweep(lib):
    # All binary32 u = 4 - n*2^-22 whose exact biased output is in [8,8.25].
    # For n in this interval, 8 - 7*n*2^-23 is exact in binary64.
    npoints = 2**21//7 + 1
    arr = f*npoints
    u = arr(*(4 - n*2**-22 for n in range(npoints)))
    out = arr()
    lib.lookup_stub(npoints,arr(),u,arr(*([0.5]*npoints)),lib.samples(),out)
    different = 0
    for n,v in enumerate(out):
        y = 8 - 7*n*2**-23
        single = rounded(y + 0.25)
        staged = rounded(rounded(y) + 0.25)
        require(v == staged, (n, v, staged))
        require((v != single) == (n%16 in (3,13)), (n,v,single))
        if v != single:
            require(abs(v-single) == 2**-20, ("ULP", n))
            different += 1
    require(different==37449 and bits32(out[3]).hex()=="4103fffe", different)

def runs(compiler, opt):
    raw, compact = [], []
    with tempfile.TemporaryDirectory() as d:
        for label, data in [("raw",raw),("compact",compact)]:
            for i, t in enumerate(tables):
                src = root/f"{label}{i}.c"
                so = Path(d)/f"{label}{i}.so"
                subprocess.run([compiler, "-std=c11", opt, "-ffp-contract=off",
                                "-fPIC", "-shared", str(src), "-lm", "-o", str(so)], check=True)
                lib = ct.CDLL(str(so))
                data.append(run(lib, t))
                if i == 0:
                    sweep(lib)
        require(raw == compact, "CSE")
        return compact

def misses(outputs, suite, n):
    return [(i,j) for i,j in combinations(range(n),2)
            if all(outputs[i][p] == outputs[j][p] for p in suite)]

first = list(product(range(2),[0,10,26]))
second = [(0,14) if p == (0,10) else p for p in first]
third = [(0,9) if p == (0,10) else p for p in first]
cases = [(12,[(1,18)]), (12,first), (13,first), (13,second),
         (15,second), (15,third), (15,points)]
def counts(xs):
    return [n*(n-1)//2 - len(misses(xs,s,n)) for n,s in cases]

require(counts(lean)==[21,66,77,78,105,105,105], counts(lean))
summary = {"lean_pairs":counts(lean),"rows":len(rows),"builds":[]}
reference = None
for cc in os.environ.get("CC_LIST","gcc clang").split():
    for opt in ["-O0","-O3"]:
        compiled = runs(cc,opt)
        require(reference is None or reference == compiled, "compiler disagreement")
        reference = compiled
        storage, c = zip(*compiled)
        require(len(set(map(tuple,storage))) == 14 and storage[0] == storage[13], "storage")
        require(counts(c)==[21,66,77,78,102,104,104], counts(c))
        require(misses(c,second,15)==[(0,13),(0,14),(13,14)], "old suite")
        require(misses(c,third,15)==misses(c,points,15)==[(0,13)], "new suite")
        require(all(bits32(c[i][p])==bits32(lean[i][p]) for i in range(13) for p in points), "exact cases")
        require([p for p in second if c[0][p] != c[14][p]]==[], "miss")
        require([p for p in third if c[0][p] != c[14][p]]==[(0,9)], "repair")
        summary["builds"].append([subprocess.check_output([cc,"--version"],text=True).splitlines()[0], opt])
summary.update(sweep_per_binary={"coordinates":299594, "one_ulp_differences":37449},
               c_pairs=counts(c), missed=misses(c,second,15), remaining=misses(c,third,15),
               classes=len(set(map(tuple,storage))),
               witnesses=[dict(table=i, u=k/8, lean=float(lean[i][(0,k)]), cpu=c[i][(0,k)])
                          for i in (0,13,14) for k in (8,14,9)])
print(json.dumps(summary,indent=2))
