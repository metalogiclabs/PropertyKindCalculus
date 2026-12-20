"""Exact maximin proof by a feasible setting and a rival witness at every setting."""
from data import *
import csv
from fractions import Fraction
assert __debug__
S=5**78
def assess(n):
    vals=[score(n,o) for o in orders]
    assert vals[0]==direct(setting(n))[2,0]*5**72 and len(set(vals))==720
    gaps=[abs(a-vals[0]) for a in vals]
    g=min(gaps[1:])
    idx=gaps.index(g)
    nearest=sorted(vals)
    print('setting',setting(n),'reference',vals[0]/S,'gap',Fraction(g,S),g/S,'nearest',orders[idx],vals[idx]/S,'min pair gap',min(y-x for x,y in zip(nearest,nearest[1:]))/S)
    return vals,g
old,a=assess(1)
new,best=assess(205394)
print('reference gap improvement',float(Fraction(best,a)))
archived={tuple(map(int,o)):int(val) for o,n,z,val in csv.reader(open('grid.csv'))}
assert len(archived)==720 and all(archived[o]==s for o,s in zip(orders,old))
assert Path('independent.csv').exists()
if __debug__:
    sep={tuple(map(int,o)):(int(oldval),int(newval)) for o,oldval,newval in csv.reader(open('independent.csv'))}
    assert len(sep)==720 and all(sep[o]==(u,v) for o,u,v in zip(orders,old,new))
    print('Lean independent action replay: all 1440 numerators agree')
assert a*762939453125 == 41973581*S and best*1000000==111616*S and 2028*a < best < 2029*a
# Exact cached partial products. For each triple there are only 1000 level choices.
witness=np.fromfile('rivals.bin',dtype='<u2')
assert witness.size==10**6 and witness.min()>0 and witness.max()<720
idx=np.arange(1000000)
digits=np.array([idx//10**i%10 for i in range(6)],dtype=np.int32)
levels=np.arange(1000)
left,right={},{}
def partial(tri,isleft):
    cache=left if isleft else right
    if tri not in cache:
        i,j,k=tri
        if isleft:
            cache[tri]=(D[i,levels%10,2:3,:]@D[j,levels//10%10]@D[k,levels//100])[:,0,:]
        else:
            cache[tri]=(D[i,levels%10]@D[j,levels//10%10]@(D[k,levels//100]@B[:,:1]))[:,:,0]
    return cache[tri]
def batch(order,ix):
    def take(tri,side):
        i,j,k=tri
        return partial(tri,side)[digits[i,ix]+10*digits[j,ix]+100*digits[k,ix]]
    return np.sum(take(order[:3],True)*take(order[3:],False),axis=1)
assert type(batch(orders[0],idx[:1])[0])==int
equal=[]
checked=0
for j in np.unique(witness):
    group=idx[witness==j]
    for k in range(0,len(group),20000):
        ix=group[k:k+20000]
        bound=abs(batch(orders[0],ix)-batch(orders[j],ix))
        assert max(bound)<=best
        equal.extend(ix[bound==best].tolist())
        checked+=len(ix)
assert checked==10**6 and 205394 in equal
winners=[i for i in equal if min(abs(score(i,o)-score(i,orders[0])) for o in orders[1:])==best]
assert winners==[205394]
print('Exact upper bounds checked:',checked, 'maximizers:',len(winners),'first 12:',sorted(winners)[:12])
print('PASS. Uniform scalar errors strictly below',best/(2*S),'give disjoint reference and rival intervals.')
for digits in [1,2,3,4]:
    def ties(vals):
        x=[round(Fraction(v,S),digits) for v in vals]
        return x.count(x[0])
    print('decimal places',digits,'original reference matches',ties(old),'new reference matches',ties(new))
