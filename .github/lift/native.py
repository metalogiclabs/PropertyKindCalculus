import json, numpy as np, spiceypy as c
print(c.tkvrsn("TOOLKIT"),c.__version__)
assert c.tkvrsn("TOOLKIT")=="CSPICE_N0067"
rows=[json.loads(s) for s in open("/tmp/tuples") if s.startswith("[")]
assert len(rows)==2
for a,row in zip((-1,1),rows):
    q=np.array(row[:4])/9
    M=np.array(row[4:]).reshape(3,3)/81
    expected=np.array([6,-2,-4,-5])*a
    assert row[:4]==expected.tolist()
    N=c.q2m(q)
    v=c.m2q(N)
    errors=[np.max(abs(N-M)),np.max(abs(c.q2m(v)-M)),np.max(abs(v-a*q)),np.max(abs(c.q2m(c.qxq(q,q))-M@M))]
    assert max(errors)<5e-15 and (np.max(abs(v-q))<5e-15)==(a==1)
    print(a, row, v, errors)
print("PASS native and PKC signed pair")
