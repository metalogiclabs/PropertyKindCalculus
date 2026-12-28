import numpy as np, spiceypy as s, random, json, itertools as it
assert s.tkvrsn("TOOLKIT")=="CSPICE_N0067"
rng=random.SystemRandom()
signs=list(it.product((-1,1),repeat=3))
names=['lat','sph','cyl','ra','az00','az01','az10','az11']
def sample(sign):
    return np.array([u*rng.uniform(.125,8) for u in sign])
def forward(f,x):
    return np.array(s.recazl(x,f[2]=='1',f[3]=='1') if f.startswith('az') else dict(lat=s.reclat,sph=s.recsph,ra=s.recrad,cyl=s.reccyl)[f](x))
def back(f,y):
    return np.array(s.azlrec(*y,f[2]=='1',f[3]=='1') if f.startswith('az') else dict(lat=s.latrec,sph=s.sphrec,ra=s.radrec,cyl=s.cylrec)[f](*y))
if __name__=='__main__':
    rng.shuffle(names)
    xs=[sample(z) for z in signs]
    json.dump([[[forward(f,k*x).tolist() for k in [1,2]] for x in xs] for f in names],open('anon.json','w'))
    json.dump([names,[x.tolist() for x in xs]],open('key.json','w'))
