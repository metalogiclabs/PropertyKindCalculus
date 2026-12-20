"""Matrix-only synthesis. All axes, signs, and coordinate entries available."""
import numpy as np,spiceypy as sp,sys,json
from pathlib import Path
from itertools import permutations,product,combinations
out=Path('results')
def find(models,ref):
    # Readings are rows of (input, flattened matrix entry). A 1 bit is a detected rival.
    m=len(models)
    full=(1<<m)-1
    masks={}
    for k in product(range(len(ref)),range(9)):
        i,j=k
        mask=sum(1<<a for a,row in enumerate(models) if row[i][j]!=ref[i][j])
        if mask:masks[k]=mask
    # Search first uncovered rival, then use direct combinations to check every tie and smaller set.
    def visit(opened,budget):
        if not opened:return ()
        if budget==0:return None
        first=opened&-opened
        for k,v in masks.items():
            if v&first:
                ans=visit(opened&~v,budget-1)
                if ans is not None:return (k,)+ans
    for size in range(1,5):
        suite=visit(full,size)
        if suite is not None:break
    assert suite
    def complete(xs):
        return all(any(row[i][j]!=ref[i][j] for i,j in xs) for row in models)
    for n in range(size):
        assert not any(complete(t) for t in combinations(masks,n))
    ties=[t for t in combinations(masks,size) if complete(t)]
    assert tuple(sorted(suite)) in ties
    return dict(minimum=size,ties=len(ties),suite=suite)
def key(x):return tuple(int(t) for t in x.flat)
E=np.eye(3,dtype=int)
def group(ms,hold):
    ix={key(m):i for i,m in enumerate(ms)}
    n=len(ms)
    assert len(ix)==n
    mul=[[ix[key(a@b)] for b in ms] for a in ms]
    assert any(mul[i][j]!=mul[j][i] for i,j in product(range(n),repeat=2))
    def check(f):return all(f[mul[i][j]]==mul[f[i]][f[j]] for i,j in product(range(n),repeat=2))
    if not hold:
        # Every unital product map is fixed by the two generator images.
        # An idempotent in a group must be the identity.
        def extend(a,b):
            r2=mul[a][a]
            t=[0,a,r2,mul[r2][a]]
            return t+[mul[c][b] for c in t]
        raw=[extend(a,b) for a,b in product(range(n),repeat=2)]
        models=[f for f in raw if check(f)]
        assert len(models)==36
        assert all(mul[a][b]==(a+(-1 if a>=4 else 1)*b)%4+4*((a//4+b//4)%2) for a,b in product(range(8),repeat=2))
        (out/'readers.csv').write_text(''.join(','.join(map(str,r))+'\n' for r in models))
    else:
        models=[[ix[key(c@m@c.T)] for m in ms] for c in ms]
        assert len(set(map(tuple,models)))==n and all(check(f) for f in models)
    ref=list(map(key,ms))
    def suite(rows):
        return find([[ref[i] for i in f] for f in rows if f!=list(range(n))],ref)
    inj=[f for f in models if len(set(f))==n]
    work={'injective':suite(inj),'readers':len(models),'injectiveCount':len(inj)}
    if not hold:
        work['productOnly']=suite(models)
        assert len(inj)==8 and work['productOnly']['minimum']==3 and work['injective']['minimum']==2
    # CSPICE replays signed representatives, in both orders for every ordered input pair.
    qs=[sp.m2q(np.ascontiguousarray(m,dtype=float)) for m in ms]
    errors=[]
    for i,j in product(range(n),repeat=2):
        for p,q in product([1,-1],repeat=2):
            r=sp.qxq(p*qs[i],q*qs[j])
            errors.append(float(np.max(abs(sp.q2m(r)-ms[mul[i][j]]))))
    assert max(errors)<1e-13
    work.update(pairs=n*n,signedComparisons=len(errors),error=max(errors),toolkit=sp.tkvrsn('TOOLKIT'))
    print(work,flush=True)
    (out/('cube.json' if hold else 'turns.json')).write_text(json.dumps(work,indent=2)+'\n')
if __name__=='__main__':
    if '--holdout' in sys.argv:
        ms=[E[:,p]*np.array(t) for p in permutations(range(3)) for t in product([1,-1],repeat=3)]
        ms=[m for m in ms if round(np.linalg.det(m))==1]
        assert len(ms)==24
        group(ms,True)
    else:
        y=np.array([[0,0,1],[0,1,0],[-1,0,0]])
        x=np.diag([1,-1,-1])
        group([np.linalg.matrix_power(y,i)@t for t in [E,x] for i in range(4)],False)
