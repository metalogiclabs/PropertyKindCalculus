"""Use only after freezing the search. No holdout is used to derive a decoder."""
import runpy,sys,random,os,json,re,yaml,csv
from pathlib import Path
from itertools import combinations
seed=os.environ['AUDIT_SEED']
rng=random.Random(seed)
def scope(thin=False):
    if thin:sys.argv.append('--thin')
    return runpy.run_path(str(Path(__file__).with_name('ground.py')))
a,b=scope(),scope(True)
ids=a['ids']
assert ids==b['ids']
U=a['U']
out=Path('results')
face=Path('requirements/naif/face')
def read(name):return yaml.safe_load((face/name).read_text())
source={r['id']:r['text'] for r in a['rules']}
statements=read('sbvr/statements.yaml')
binding={k:v['identifier'] for k,v in read('ac_sbvr.yaml')['bindings'].items() if k!='__case__'}
graph={n['id']:n['title'] for n in read('ac_graph.yaml')['nodes'] if n['kind']=='REQUIREMENT'}
forms={x['node']:x for x in read('ac_sbvr.formulations.yaml')['formulations']}
def stale(mapping):
    assert set(binding)==set(graph)==set(forms) and set(binding.values())==set(mapping) and len(mapping)==8
    return {n for n,k in binding.items() if not (forms[n]['identifier']==k and
            source[k]==mapping[k]==forms[n]['statement']==graph[n])}
assert not stale(statements) and not stale(dict(reversed(list(statements.items()))))
for n,k in binding.items():assert stale({**statements,k:statements[k]+' changed'})=={n}
ann=Path('requirements/PropertyKindCalculus/Requirements/RotationAnnotations.lean').read_text()
links=re.findall(r'attribute \[requirement "R20" (specifies|proves) "([^"]+)"\]\s*\n  ([^\n]+)',ann)
evidence={k:(role,d) for role,k,d in links}
assert len(evidence)==len(links)==26 and set(evidence)<=set(ids)
data=[json.loads((out/(name+'.json')).read_text()) for name in ('paired','thin')]
assert all(v['rules']==ids for v in data)
isolated=set.union(*(set(d['witnesses']) for d in data))
assert isolated==set(ids)-{'spice-quaternion-is-not-engineering-quaternion'}
with (out/'ledger.csv').open('w') as fd:
    z=csv.writer(fd)
    z.writerow(['rule','source','FACE node','R20 role','Lean citation','isolated in','alternative relations under intact rules','no alternative in these scopes'])
    for r in a['rules']:
        k=r['id']
        alt=[t for t in r['read'] if any(d['alternatives'][t]['status']=='alternative' for d in data)]
        z.writerow([k,r['source'],next((n for n,i in binding.items() if k==i),''),*evidence.get(k,('','')),
                    ' '.join(n for n,v in zip(['paired','thin'],data) if k in v['witnesses']),
                    ' '.join(alt),' '.join(t for t in r['read'] if t not in alt)])
print('FACE copies 8/8 match and 8/8 stale detected. Control reorder passed. R20 citations:',len(links),flush=True)
def differs(keep,goals):
    for s in [a,b]:
        m=s['query'](keep,goals)
        if m is not None:return s['violations'](m)&goals
    return None
def fit(mask):
    kept=U-mask
    conflicts=[]
    while True:
        proposed=a['minima'](conflicts)
        bad=differs(kept|proposed,mask)
        if bad is None:return proposed,conflicts
        assert bad and not bad&proposed
        conflicts.append(bad)
def all_minima(mask):
    # Independent exhaustive oracle. A retained row is a failing witness if its sole
    # false rule is among the uncorrected deletions. All 47 rows + one positive control.
    valid=[]
    for n in range(len(mask)+1):
        for c in combinations(sorted(mask),n):
            if not any(not (set(c)&row) for row in table if row<=mask):
                valid.append(frozenset(c))
    return [v for v in valid if len(v)==len(valid[0])]
table=[{ids.index(k)} for k in isolated]
assert fit(set())[0]==frozenset()
tests=[]
for i in range(48):
    while True:
        mask={i}|set(rng.sample(sorted(U-{i}),1+i%4))
        if all(t["omitted"]!=sorted(mask) for t in tests):break
    repair,trace=fit(mask)
    oracle=all_minima(mask)
    assert oracle==[repair]
    tests.append(dict(omitted=sorted(mask),restored=sorted(repair),conflicts=list(map(sorted,trace))))
assert len({tuple(t['omitted']) for t in tests})==48
print('multi-removal',len(tests),'subsets',sum(2**len(t['omitted']) for t in tests),'conflicts',sum(len(t['conflicts']) for t in tests),'seed',seed)
(out/'masks.json').write_text(json.dumps(dict(seed=seed,tests=tests),indent=1)+'\n')
