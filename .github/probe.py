import sys, numpy as np,spiceypy as s
from collections import Counter
n=0; err=Counter(); seen=set(); dev=0; half=0
def check(label,a,b,sign=False):
    e=float(np.max(np.abs(a-b)))
    if sign:e=min(e,float(np.max(np.abs(a+b))))
    if not (e<1e-12):raise ValueError((label,a,b,e))
    err[label]=max(err[label],e)
for l in sys.stdin:
    vals=np.array([int(v) for v in l.strip()[1:-1].split(',')],dtype=float)
    assert vals.shape==(52,)
    p,q,t,u=vals[:16].reshape(4,4);a,b,c,d=vals[16:].reshape(4,3,3)
    r=s.qxq(p,q)
    check('qxq',t,r);check('engineering',u,r)
    if tuple(p) not in seen:
        seen.add(tuple(p))
        m=s.q2m(p)
        check('q2m',a/(p@p),m)
        check('transpose',d/(p@p),m.T)
        check('m2q +/-',s.m2q(m),p/np.linalg.norm(p),True)
        half+=int(p[0]==0)
    check('q2m(product)',b/(r@r),s.q2m(r))
    check('mxm',c/(r@r),s.mxm(s.q2m(p),s.q2m(q)))
    check('integer composition',b,c)
    dev+=int(np.max(np.abs(s.q2m(s.qxq(q,p))-s.q2m(r)))>1e-8)
    n+=1
assert (n,len(seen))==(7744,88)
print(s.tkvrsn("TOOLKIT"),n,'pairs',len(seen),'quaternions',half,'half turns',dev,'distinguish reversed matrix order')
print('max absolute errors',dict(err))
