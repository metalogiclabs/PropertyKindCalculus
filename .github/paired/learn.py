from itertools import combinations as choose,product
import json,math
X,C=json.load(open('anon.json'))
assert all(max(C[i][i])<=1e-10 for i in range(8))
def cuts(a,b):
    return [y<0 for y in a]+[a[1]>math.pi/2,a[1]>math.pi]+[abs(u-v)>1e-9 for u,v in zip(a,b)]
rows=[[q for pair in w for q in cuts(*pair)] for w in X]
pairs=list(choose(range(8),2))
def mask(f):
    return sum(1<<k for k,(i,j) in enumerate(pairs) if f(i,j))
R=mask(lambda i,j:any(math.dist(u[0],v[0])>1e-10 for u,v in zip(X[i],X[j])))
P=mask(lambda i,j:max(C[i][j]+C[j][i])>1e-10)
M=[mask(lambda i,j:rows[i][q]!=rows[j][q]) for q in range(64)]
def join(S):
    u=0
    for k in S:u|=k
    return u
def optimal(T,exact):
    by={}
    for q,m in enumerate(M):
        if m:by.setdefault(m,[]).append(q)
    for d in range(len(by)+1):
        out=set()
        for B in choose(by,d):
            u=join(B)
            if (u==T if exact else u&T==T):
                for ids in product(*(by[k] for k in B)):out.add(tuple(sorted(ids)))
        if out:return out
    raise ValueError("impossible")
print("TABLE",M,R,P,R.bit_count(),P.bit_count())
data=[]
for exact in [True,False]:
    A,B=[optimal(t,exact) for t in [R,P]]
    def stats(F):
        return [len(min(F)),len(F),min(F),sorted(set.intersection(*map(set,F))),sorted(set.union(*map(set,F)))]
    # Distinct suites are expanded even if questions induce identical cuts.
    best=max((len(set(a)&set(b)),a,b) for a,b in product(A,B))
    print("EXACT" if exact else "COVER",stats(A),stats(B),"joint",len(A&B),"max overlap",best)
    data.append([sorted(A),sorted(B)])
json.dump([M,R,P,data],open("sealed.json","w"))
