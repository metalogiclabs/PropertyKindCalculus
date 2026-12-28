# Independent post-score audit of the frozen coordinate draw. No native dependencies.
import math as m,itertools as it,json,hashlib
read=lambda p:json.load(open(p+'.json'))
key,train=read('key')
Q,pred=read('sealed')
hold=read('held')
anon=read('anon')
for f,h in [('sealed','06cba12c88ad88e35832854a47f145c2a01427ca818f03721d9d2d667f601490'),('key','f47147054dc43e6d7c8cc73966352ad0e6f2537efe117cfb75575c4cbe95e959'),('anon','84903f565fe627aed079778a83b76a1a791a6edcecdb6f937c540f255c7b2238')]:
    assert hashlib.sha256(open(f+'.json','rb').read()).hexdigest()==h
assert len(hold)==64 and all(len(xs)==8 for xs in hold)
def encode(f,x):
    a,b,c=x
    R=m.hypot(*x); r=m.hypot(a,b); u=m.atan2(b,a); v=m.atan2(c,r)
    if f=='lat':return R,u,v
    if f=='sph':return R,m.pi/2-v,u
    if f=='cyl':return r,u%m.tau,c
    if f=='ra':return R,u%m.tau,v
    return R,(u if f[2]=='1' else -u)%m.tau,v if f[3]=='1' else -v
def decode(f,y):
    r,u,v=y
    if f=='sph':u,v=v,m.pi/2-u
    if f.startswith('az'):
        if f[2]=='0':u=-u
        if f[3]=='0':v=-v
    if f=='cyl':h,z=r,v
    else:h,z=r*m.cos(v),r*m.sin(v)
    return h*m.cos(u),h*m.sin(u),z
def answers(f,xs):
    bits=[]
    for x in xs:
        y=encode(f,x);z=encode(f,[2*t for t in x])
        bits.extend([t<0 for t in y]+[y[1]>m.pi/2,y[1]>m.pi]+[abs(b-a)>1e-9 for a,b in zip(y,z)])
    return bits
assert max(m.dist(encode(f,[v*k for v in x]),anon[i][j][k-1]) for i,f in enumerate(key) for j,x in enumerate(train) for k in (1,2))<1e-10
pairs=set(it.combinations(range(8),2))
raw=set();phys=set();directed=set()
for xs in hold:
    cols=[answers(f,xs) for f in key]
    assert [[row[k] for k in Q] for row in cols]==pred
    for x in xs:
        ys=[encode(f,x) for f in key]
        for i,j in pairs:
            if m.dist(ys[i],ys[j])>1e-10:raw.add((i,j))
            for a,b in ((i,j),(j,i)):
                if m.dist(x,decode(key[b],ys[a]))>1e-10:
                    directed.add((a,b));phys.add((i,j))
def minimum(goal):
    masks=[{(i,j) for i,j in pairs if cols[i][k]!=cols[j][k]} for k in range(64)]
    for d in range(5):
        for suite in it.combinations(range(64),d):
            if set().union(*(masks[k] for k in suite))==goal:
                for xs in hold:
                    tab=[answers(f,xs) for f in key]
                    assert {(i,j) for i,j in pairs if any(tab[i][k]!=tab[j][k] for k in suite)}==goal
                return suite
print('REPLAY',len(raw),len(phys),len(directed),'raw / physical / directed')
print('MINIMUM on final batch, revalidated on all',minimum(raw),minimum(phys))
print('EXTRA',[(key[i],key[j]) for i,j in raw-phys])
assert len(raw)==27 and len(phys)==25 and len(directed)==50
