from world import *
import math, hashlib
key,x0=json.load(open('key.json'))
Q,pred=json.load(open('sealed.json'))
print("SEALED",hashlib.sha256(open('sealed.json','rb').read()).hexdigest())
print("REVEAL",key,Q,pred)
assert sorted(names)==sorted(key)
# Fresh samples only after sealed predictions exist. Reconstruct features independently.
def bit(f,x,c):
    y=forward(f,x)
    if c<3:return int(y[c]<0.)
    if c<5:return int(y[1]>(math.pi/2 if c==3 else math.pi))
    return int(abs(forward(f,2*x)[c-5]-y[c-5])>1e-9)
pairs=list(it.combinations(range(8),2))
calls=hits=0
distinguished=set()
bad=set()
misses=0
fixtures=[]
from pathlib import Path
replay=json.load(open('held.json')) if Path('held.json').exists() else None
for trial in range(64):
    xs=[np.array(x) for x in replay[trial]] if replay else [sample(sign) for sign in signs]
    fixtures.append([x.tolist() for x in xs])
    for i,f in enumerate(key):
        got=[bit(f,xs[q//8],q%8) for q in Q]
        misses+=got!=pred[i]
    for x in xs:
        y=[forward(f,x) for f in key]
        for i,f in enumerate(key):
            calls+=1
            hits+=int(np.linalg.norm(x-back(f,y[i]))<1e-10)
        for i,j in pairs:
            if np.linalg.norm(y[i]-y[j])>1e-10:distinguished.add((i,j))
            try:
                if np.linalg.norm(back(key[j],y[i])-x)>1e-10:bad.add((i,j))
            except s.utils.exceptions.SpiceyError:
                bad.add((i,j))
expected={(i,j) for i,j in pairs if pred[i]!=pred[j]}
print("HELDOUT",len(fixtures),"batches",len(xs)*64,"vectors",hits,calls,"roundtrip; misses",misses,"separated",len(distinguished),"cross failures",len(bad))
print("OBSERVED TIES",[(key[i],key[j]) for i,j in pairs if (i,j) not in distinguished])
print("CROSS TIES",[(key[i],key[j]) for i,j in pairs if (i,j) not in bad])
# Compare all smaller fixed subsets with separate brute force masks on training data.
masks=set()
for q in range(64):
    col=[bit(f,np.array(x0[q//8]),q%8) for f in key]
    masks.add(frozenset((i,j) for i,j in pairs if col[i]!=col[j]))
assert not any(set().union(*u)>=distinguished for u in it.combinations(masks,len(Q)-1))
print("LOWER bound checked",len(Q)-1)
x=np.array([1.,-1.,1.])
for f in names:print("WITNESS",f,forward(f,x))
json.dump(fixtures,open("held.json","w"))
assert hits==calls and not misses and distinguished==expected
