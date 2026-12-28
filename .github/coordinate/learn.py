import itertools as it,json,math
X=json.load(open("anon.json"))
def cuts(a,b):
    return [y<0 for y in a]+[a[1]>math.pi/2,a[1]>math.pi]+[abs(u-v)>1e-9 for u,v in zip(a,b)]
rows=[[v for pair in w for v in cuts(*pair)] for w in X]
pairs=list(it.combinations(range(len(X)),2))
def mask(k):
    return sum(1<<t for t,(i,j) in enumerate(pairs) if rows[i][k]!=rows[j][k])
masks={}
for k in range(len(rows[0])):
    m=mask(k)
    if m:masks.setdefault(m,k)
def union(ms):
    total=0
    for m in ms:total|=m
    return total
goal=union(masks)
for d in range(len(masks)+1):
    best=next((s for s in it.combinations(masks,d) if union(s)==goal),None)
    if best is not None:break
Q=[masks[m] for m in best]
pred=[[int(r[k]) for k in Q] for r in rows]
json.dump([Q,pred],open('sealed.json','w'))
print('ANONYMOUS',len(rows),'questions',len(rows[0]),'distinct cuts',len(masks),'minimum',d,'pairs',goal.bit_count(),'chosen',Q)