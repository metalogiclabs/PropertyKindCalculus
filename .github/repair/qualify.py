"""Independent differential check. Run at PKC root with MathGraph on PYTHONPATH."""
import itertools
import json
import math
import random
import subprocess
from collections import Counter

import numpy as np
import spiceypy as c
from mathgraph_check.pkc import encode

assert __debug__ and c.tkvrsn("TOOLKIT") == "CSPICE_N0067"
print(c.tkvrsn("TOOLKIT"), c.__version__)
rng = random.Random(147153)
tiny = math.ulp(0.)
cases = []
def add(kind, *values):
    norm = math.hypot(*values)
    cases.append((kind, tuple(v/norm for v in values)))

for axis in range(4):
    for zeros in itertools.product([0., -0.], repeat=3):
        v = list(zeros)
        v.insert(axis, 1.)
        add("axis", *v)
for t in [tiny, 2.**-1022, 2.**-540, 2.**-53, 1e-12, 1e-7]:
    for sign in (1,-1):
        for v in [(sign*t,1,2,3), (1,t*sign,2,3), (1,t*sign,0,0), (t*sign,1,0,0)]:
            add("boundary", *v)
for s in itertools.product([-1,1], repeat=4):
    for u in [1., math.nextafter(1.,0.), math.nextafter(1.,2.)]:
        add("tie", s[0]*u, *s[1:])
for _ in range(512):
    v = [rng.gauss(0,1) for _ in range(4)]
    add("general", *v)
    add("half", 0., *v[1:])
    add("near", rng.choice([tiny,1e-16,-1e-17]), *v[1:])
cases.extend([("collision",(v,2/3,2/3,1/3)) for v in (tiny,0.)])
cases = [(k,tuple(a*x for x in q)) for k,q in cases for a in [1,-1]]

def integers(q):
    d = max(x.as_integer_ratio()[1] for x in q)
    return [n*(d//den) for n,den in map(float.as_integer_ratio,q)], d

inputs = [integers(q) for _,q in cases]
data = "".join(" ".join(map(str, row))+"\n" for row,_ in inputs)
run = subprocess.run(["lean","--run",".github/repair/Probe.lean"],
                     input=data, text=True, capture_output=True)
if run.returncode:
    raise RuntimeError(run.stdout[:1500]+run.stderr[:1500])
rows = [json.loads(s) for s in run.stdout.splitlines() if s.startswith("[")]
assert len(rows) == len(cases)
errors = Counter()
stats = Counter()
def check(name, a, b):
    error = float(np.max(np.abs(np.array(a)-np.array(b))))
    assert error <= 8e-15, (name,error,a,b)
    errors[name] = max(errors[name],error)

for (kind,q),row,(_,d) in zip(cases,rows,inputs):
    p = tuple(n/d for n in row[:4])
    assert p == (q[0], -q[1], -q[2], -q[3])
    exact = np.array([n/(d*d) for n in row[4:]]).reshape(3,3)
    raw = encode(q)
    signed = encode(q,tuple)
    neg = tuple(-v for v in q)
    assert raw == encode(neg) and not hasattr(raw,"flip")
    assert raw.matrix == signed.matrix and signed.flip != encode(neg,tuple).flip
    scalar = lambda t: t[0]
    assert (encode(q,scalar) == encode(neg,scalar)) == (q[0]==0)
    m = np.array(raw.matrix).reshape(3,3)
    native = c.q2m(np.array(p))
    out = signed.representative()
    check("PKC", m, exact)
    check("CSPICE", m, native)
    check("signed", out, p)
    check("roundtrip", c.q2m(np.array(out)), native)
    v = c.m2q(m)
    check("native_lift", v if np.dot(p,v)>0 else -v, out)
    stats["canonical_wrong_sign"] += int(np.dot(p,v)<0)
    stats["numeric_change"] += int(out != p)
    def leading(t):
        return next(x>0 for x in t if x)
    naive = v if leading(v)==leading(p) else -v
    stats["leading_wrong_sign"] += int(np.dot(p,naive)<0)
    stats["scalar_only_ambiguous"] += int(q[0]==0)
    assert np.dot(p,out) > .99999999999999

print("CASES",len(cases),dict(Counter(k for k,_ in cases)))
print("MAX",dict(errors),"CONTROLS",dict(stats))
assert stats["leading_wrong_sign"] > 0 and stats["canonical_wrong_sign"] == len(cases)//2
# Real arithmetic can preserve this scalar distinction. Binary64 loses it.
# Dense axis makes the tiny cross terms round away in every off-diagonal.
a = (tiny,2/3,2/3,1/3)
b = (0.,*a[1:])
assert encode(a,tuple)==encode(b,tuple) and a!=b
assert np.array_equal(c.q2m(np.array(a)),c.q2m(np.array(b)))
print("PASS signed hemisphere. Exact numeric collision:", a,b)

# Fix the domain and measure minima by an independent partition count.
import struct
from collections import defaultdict
from mathgraph_check.repair import Repair

def qualify_table(rows, name):
    table = Repair.fit(rows)
    oracle = defaultdict(set)
    for m, answer in rows:
        oracle[m].add(answer)
        code = table.tag(m, answer)
        assert 0 <= code < 2**table.bits
        assert table.read(m,code) == answer
    n = max(map(len,oracle.values()))
    assert 2**table.bits >= n and (not table.bits or 2**(table.bits-1) < n)
    print("FINITE", name, "inputs",len(rows),"matrices",len(oracle),
          "max answers", n, "minimum bits",table.bits)
    return table.bits

labels = []
for _,q in cases:
    rec = encode(q,tuple)
    p = (q[0],-q[1],-q[2],-q[3])
    labels.append((rec.matrix, rec.flip, p, struct.pack(">4d", *p)))
assert qualify_table([(m,m) for m,_,_,_ in labels],"rotation")==0
assert qualify_table([(m,f) for m,f,_,_ in labels],"lift")==1
assert qualify_table([(m,p) for m,_,p,_ in labels],"values")>1
assert qualify_table([(m,b) for m,_,_,b in labels],"bytes")>1

# Four distinct numerical tuples collapse in both implementations.
four = [a,b,tuple(-v for v in a),tuple(-v for v in b)]
assert len({encode(q).matrix for q in four})==1
assert len({tuple(c.q2m(np.array([q[0],-q[1],-q[2],-q[3]])).flat) for q in four})==1
assert qualify_table([(encode(q).matrix,q) for q in four],"witness")==2
