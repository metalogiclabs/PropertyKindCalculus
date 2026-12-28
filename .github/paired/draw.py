from world import *
rng.shuffle(names)
xs=[sample(sign) for sign in signs]
obs=[[[forward(f,k*x).tolist() for k in [1,2]] for x in xs] for f in names]
cost=[[[float(np.linalg.norm(back(g,forward(f,x))-x)) for x in xs] for g in names] for f in names]
assert np.isfinite(cost).all() and np.isfinite(obs).all()
json.dump([obs,cost],open("anon.json","w"))
json.dump([names,[x.tolist() for x in xs]],open("key.json","w"))
