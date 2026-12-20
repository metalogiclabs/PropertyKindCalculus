from ground import *
import collections
out=Path('results')
out.mkdir(exist_ok=True)
scope='thin' if '--thin' in sys.argv else 'paired'
full=solve(tuple((g,) for g in gates))
assert full is not None
def model(v):
    return {str(k):sorted(list(row) for row in data) for k,data in database(v).items() if not k.startswith('type:')}
witnesses={}
for i in sorted(U):
    v=query(U-{i},{i})
    if v is not None:
        assert violations(v)=={i}
        witnesses[i]=v
print(scope,'isolated',len(witnesses),'remaining',names(U-set(witnesses)),flush=True)
# Compute the actual graph of connected predicates, then check for a change
# of each relation under all 48 clauses with everything else fixed. If none
# exists, allow coupled changes inside the component. Record all witnesses.
reads={r['id']:set(r['read']) for r in rules}
bykey=collections.defaultdict(list)
for (k,row),a in atoms.items():bykey[k].append(a)
def component(keys):
    larger=keys.union(*(s for s in reads.values() if s&keys))
    return keys if larger==keys else component(larger)
def opposite(a):return -a if a in full else a
def change(key,free):
    fixed=[(-opposite(a),) for k in bykey if k not in free for a in bykey[k]]
    flip=tuple(opposite(a) for a in bykey[key])
    return solve(tuple((g,) for g in gates)+tuple(fixed)+(flip,))
scan={}
for k in sorted(set.union(*reads.values())):
    if k not in bykey:
        scan[k]=dict(status='fixed by scope')
        continue
    v=change(k,{k})
    if v is None:v=change(k,component({k}))
    if v is None:
        scan[k]=dict(status='unique in this scope')
        continue
    # Recursively shrink the cone of other relations required to vary.
    free={p for p in bykey if any((a in v)!=(a in full) for a in bykey[p])}
    for t in sorted(free-{k}):
        alt=change(k,free-{t})
        if alt is not None:free.remove(t);v=alt
    assert not violations(v)
    scan[k]=dict(status='alternative',varied=sorted(free),delta=[(p,row,a in v) for (p,row),a in atoms.items() if (a in v)!=(a in full)])
# A rule deletion and a change in facts under intact rules ask different questions.
obj=dict(domains=D,optional=sorted(optional),reference=model(full),rules=ids,
    witnesses={ids[i]:model(v) for i,v in witnesses.items()},alternatives=scan)
(out/(scope+'.json')).write_text(json.dumps(obj,sort_keys=True,indent=1)+'\n')
print(scope,collections.Counter(x['status'] for x in scan.values()),flush=True)
