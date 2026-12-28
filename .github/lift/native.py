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

# Independent direct-vector oracle via engineering coordinates and cross products.
import itertools
eng=np.array([2.,4.,5.,6.])/9
def act(e,b):
    v=e[:3]; w=e[3]
    return (w*w-np.dot(v,v))*b+2*v*np.dot(v,b)-2*w*np.cross(v,b)
oracle=np.column_stack([act(eng,b) for b in np.eye(3)])
assert np.max(abs(oracle-M))<5e-15
counts=np.zeros((3,4),dtype=int)
err=0.
for perm in itertools.permutations(range(4)):
    for signs in itertools.product([-1,1],repeat=4):
        q=eng[list(perm)]*signs
        for i,mode in enumerate([0,1,-1]):
            tuple_ok=[]; rot_ok=[]
            for a,row in zip((-1,1),rows):
                p=q*a
                if p[0]*mode<0:p=-p
                mat=c.q2m(p)
                out=c.m2q(mat)
                assert out[0]>=0
                err=max(err,np.max(abs(c.q2m(out)-mat)))
                tuple_ok.append(np.max(abs(p-np.array(row[:4])/9))<5e-15)
                rot_ok.append(np.max(abs(mat-oracle))<5e-15)
            counts[i]+=np.array([tuple_ok[1],tuple_ok[0],all(tuple_ok),all(rot_ok)],dtype=int)
print("CENSUS positive negative both rotation",counts.tolist(),"max error",err)
assert counts.tolist()==[[1,1,1,2],[2,0,0,2],[0,2,0,2]] and err<5e-15
# A transformation outside the candidate set survives both probes.
def exception(e):
    q=np.r_[e[3],-e[:3]]
    return -q if np.all(e[:3]==0) else q
assert all(np.max(abs(exception(a*eng)-np.array(r[:4])/9))<5e-15 for a,r in zip((-1,1),rows))
assert exception(np.array([0.,0.,0.,1.]))[0]==-1
print("PASS outside-family negative control")
