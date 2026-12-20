from itertools import permutations,product
from math import atan2, pi
from functools import reduce
import numpy as np
import spiceypy as sp
print(sp.tkvrsn('TOOLKIT'),sp.__version__,np.__version__)
tol=128*np.finfo(float).eps
turns=(pi/2,pi/2,-pi/2)
axes=(3,1,3)
def spice(x,axes,seq):
    return sp.eul2m(*(x[i] for i in seq),*(axes[i] for i in seq))
def product3(ms):
    return reduce(np.matmul,ms)
def exact(axis,c,s):
    if axis==1: return np.array([[5,0,0],[0,c,s],[0,-s,c]])
    if axis==2: return np.array([[c,0,-s],[0,5,0],[s,0,c]])
    return np.array([[c,s,0],[-s,c,0],[0,0,5]])
orders=list(permutations(range(3)))
scores=[]
for mask in product([0,1],repeat=3):
    angles=[a*b for a,b in zip(turns,mask)]
    mats=[exact(ax,0 if b else 5,b*sgn*5) for ax,b,sgn in zip(axes,mask,[1,1,-1])]
    for order in orders:
        r=spice(angles,axes,order)
        assert np.max(np.abs(r-product3([mats[i] for i in order])/125)) < tol
        assert np.max(np.abs(r.T@r-np.eye(3)))<tol
        if sum(mask)<=1: assert np.max(np.abs(r-spice(angles,axes,orders[0])))<tol
        if sum(mask)==3: scores.append(round(r[2,0]))
assert scores==[-1,0,0,0,0,1]
print('3-1-3: 48 exact vs eul2m comparisons, 48 round trips. Z readings',scores)
# A reader switching the order only on an untested pair passes the five observations.
def switched(mask):
    return spice([a*b for a,b in zip(turns,mask)],axes,orders[-1 if mask==(1,1,0) else 0])
for mask in product([0,1],repeat=3):
    err=np.max(np.abs(switched(mask)-spice([a*b for a,b in zip(turns,mask)],axes,orders[0])))
    assert (err>tol)==(mask==(1,1,0))
print('Switching reader escapes the five checks and differs on (1,1,0)')
# Six nonidentity baselines. Each slot has ten rational rotations.
cs=[(3,4),(4,-3),(-3,4),(-4,-3),(0,5),(5,0),(4,3),(-3,-4),(-5,0),(0,-5)]
axes=[3,1,3,2,1,2]
grid=np.array([[exact(ax,*v) for v in cs] for ax in axes],dtype=np.int64)
seq=tuple(range(6))
b=(0,1,2,3,6,7)
# Lean generates the test from a million allowed settings.
from pathlib import Path
rows=Path('grid.csv').read_text().splitlines()
assert len(rows)==720
by_order={}
for line in rows:
    perm,n,zero,selected=line.split(',')
    by_order[tuple(map(int,perm))]=(int(n),int(zero),int(selected))
assert set(by_order)==set(permutations(seq))
assert {r[0] for r in by_order.values()}=={1}
w=tuple(by_order[seq][0]//10**i%10 for i in seq)
def read(x): return product3([grid[i,j] for i,j in enumerate(x)])
def one(i,t): return b[:i]+(t,)+b[i+1:]
B=read(b)
assert not np.array_equal(B,5**6*np.eye(3))
assert np.array_equal(B.T@B,5**12*np.eye(3,dtype=np.int64))
D=np.array([[read(one(i,t))@B.T for t in range(10)] for i in seq])
def prediction(order):
    return product3([D[i,w[i]].astype(object) for i in order])@B.astype(object)
assert np.array_equal(prediction(seq),read(w).astype(object)*5**72)
ss=[]
for order in permutations(seq):
    _,zero,chosen=by_order[order]
    assert prediction(order)[2,0]==chosen
    assert (product3([D[i,0].astype(object) for i in order])@B.astype(object))[2,0]==zero
    ss.append(chosen)
assert sum(v[1]==by_order[seq][1] for v in by_order.values())==6
print("all 1440 Lean scores agree, first test leaves six orders and the selected test leaves one")
print('exact six-stage scores:',len(set(ss)),'distinct, target matches',ss.count(ss[0]))
assert len(set(ss))==720 and ss.count(ss[0])==1
angles=[atan2(s,c) for c,s in cs]
def triples(offset):
    rows=list(product(range(10),repeat=3))
    ids=range(offset,offset+3)
    ref=np.array([spice([angles[j] for j in r],axes[offset:offset+3],range(3)) for r in rows])
    integer=np.array([product3([grid[i,j] for i,j in zip(ids,r)]) for r in rows])
    pred=np.array([product3([D[i,j]/5**12 for i,j in zip(ids,r)]) for r in rows])
    return ref,integer,pred
left,L,P=triples(0)
right,R,Q=triples(3)
err=0
for i in range(0,1000,25):
    u=slice(i,i+25)
    ref=left[u,None]@right
    target=(L[u,None]@R)/5**6
    pred=P[u,None]@Q@(B/5**6)
    err=max(err,np.max(abs(target-ref)),np.max(abs(target-pred)))
assert err<tol
print('55 matrix observations + one scalar, 720 orders, 1000000 configurations, worst entry error',err,'threshold',tol)
D=D.astype(object)
L,R=L.astype(object),R.astype(object)
def thirds(i):
    return np.array([D[i,u]@D[i+1,v]@D[i+2,w] for u,v,w in product(range(10),repeat=3)],dtype=object)
a,b=thirds(0),thirds(3)@B.astype(object)
assert np.array_equal(a[123],D[0,1]@D[1,2]@D[2,3])
total=0
for i in range(0,1000,25):
    direct=(L[i:i+25,None]@R)*5**72
    predicted=a[i:i+25,None]@b
    assert predicted.shape==(25,1000,3,3)
    assert np.array_equal(predicted,direct)
    total+=predicted.size
print(total,'exact rational entries')

# Nonorthogonal, noncommuting shear baselines, including singular changed stages.
A=np.array([[[[1,i],[0,1]],[[0,0],[i,1]],[[2,1],[1,3]]] if i%2 else
            [[[1,0],[i,1]],[[0,i],[0,1]],[[1,2],[3,4]]] for i in [1,2,3,4]],dtype=object)
def chain(x):
    return product3([A[i,t] for i,t in enumerate(x)])
B=chain([0]*4)
U=np.array([[B[1,1],-B[0,1]],[-B[1,0],B[0,0]]],dtype=object)
assert np.array_equal(B@U,np.eye(2)) and not np.array_equal(U,B.T)
obs={(i,t):chain([t if j==i else 0 for j in range(4)]) for i in range(4) for t in range(3)}
for x in product(range(3),repeat=4):
    actual=chain(x)
    predicted=product3([obs[i,t]@U for i,t in enumerate(x)])@B
    assert np.array_equal(predicted,actual)
print('81 exact nonrotation products including singular changed settings')
