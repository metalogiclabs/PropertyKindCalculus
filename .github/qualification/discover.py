"""Paired models for one question. Does the declared TK record determine its conversion?"""
from read_rules import *
from itertools import product,combinations
from collections import deque
out=Path('results')
out.mkdir(exist_ok=True)
def write(name,obj): (out/name).write_text(json.dumps(obj,indent=2,sort_keys=True)+'\n')
# The four rotations about +Y in steps of pi/2 form C4. Their signed SPICE
# lifts form C8. The two styles are disjoint tagged copies with the same index
# after style conversion. Part names identify occurrences, not numerical equality.
R=range(4); S=range(8); K=list(product('SE',S)); forms=('M','Q','A')
F=forms+('icrf','J2000'); X='J2000'
O='(fixed-offset-frame)(isOffsetFrom)(relative-frame)'
target='convertsVectors'
db={}
def domain(n,values):
    xs=tuple(values)
    assert xs and len(xs)==len(set(xs))
    db['type:'+n]=xs
    db['is:'+n]={(x,) for x in xs}
def relation(n,values): db[n]=set(values)
for n in ('matrix','rotation-matrix','rotation','orthogonal-matrix','right-handed-basis'): domain(n,R)
domain('coordinate-system-rotation',[3])
domain('counterclockwise-rotation',[1])
domain('vector-rotation',[1])
domain('coordinate-axis',[1,2,3])
domain('angle',range(4));domain('rotation-angle',range(4));domain('euler-angle',range(3))
domain('angle-unit',['radians','degrees','arcseconds','arcminutes','hourangle','minuteangle','secondangle'])
relation('(coordinate-system-rotation)(isAbout)(coordinate-axis)',[(3,2)])
relation('(coordinate-system-rotation)(isBy)(rotation-angle)',[(3,3)])
relation('hasPositiveMeasure',[(1,)])
relation('isMeasuredIn',((a,'radians') for a in range(4)))
relation('eulerAngleIsAbout',enumerate([3,1,3]))
relation('hasDeterminantOne',((i,) for i in R))
relation('hasColumnsThatForm',((i,i) for i in R))
relation('isTransposeOf',((-i%4,i) for i in R))
for n in ['isMatrixProductOf','isCompositionOf']:relation(n,(((i+j)%4,i,j) for i,j in product(R,R)))
relation('(rotation-matrix)(represents)(rotation)',((i,i) for i in R))
for n in ['quaternion','unit-quaternion','scalar-part','vector-part']: domain(n,K)
domain('spice-quaternion',[('S',i) for i in S])
domain('engineering-quaternion',[('E',i) for i in S])
domain('quaternion-style','SE')
relation('isOfStyle',((q,q[0]) for q in K))
for n in ['scalar','vector']:relation('('+n+'-part)(isPartOf)(quaternion)',((q,q) for q in K))
relation('hasUnitLength',((q,) for q in K))
relation('representsMatrix',((q,q[1]%4) for q in K))
relation('representsRotation',((('S',i),i%4) for i in S))
relation('isNegativeOf',(((s,(i+4)%8),(s,i)) for s,i in K))
relation('isConjugateOf',(((s,-i%8),(s,i)) for s,i in K))
relation('isQuaternionProductOf',((('S',(i+j)%8),('S',i),('S',j)) for i,j in product(S,S)))
relation('(engineering-quaternion)(isEquivalentTo)(spice-quaternion)',((('E',i),('S',i)) for i in S))
for n in ['reference-frame','frame-name','frame-id-code','frame-origin']: domain(n,F)
domain('frame-class',[1,4]);domain('inertial-frame',[X,'icrf'])
domain('fixed-offset-frame',forms);domain('relative-frame',[X]);domain('frame-definition',forms)
for n in ['hasFrameName','hasFrameIdCode','(frame-origin)(isPartOf)(reference-frame)']:relation(n,((i,i) for i in F))
relation('hasFrameClass',((i,4 if i in forms else 1) for i in F))
relation(O,((i,X) for i in forms));relation('hasFrameDefinition',((i,i) for i in forms))
relation('(reference-frame)(isARealizationOf)(reference-system)',[('icrf','icrs')])
relation('statesMatrix',[('M',1)]);relation('statesQuaternion',[('Q',('S',1))])
relation('statesEulerAngle',[('A',i) for i in range(3)])
relation(target,[(1,f,X) for f in forms])
# Do not guess the other 47 are unaffected. Derive dependencies from all clauses.
affected=[r for r in rules if target in r['read']]
ledger=[]
for r in rules:
    good,fired=r['check'](db)
    assert good and fired>0,(r['id'],fired,good)
    ledger.append(dict(id=r['id'],domain=r['domain'],source=r['source'],relations=r['read'],active=fired))
write('coverage.json',ledger)
print('48 distinct rules with active instances, source file hashes verified:',len(docs))
print('Rules reading',target, [r['id'] for r in affected])
# Enumerate every ternary conversion relation on the four matrices and three frame pairs.
edges=list(product(R,forms,[X]))
models=[]
for mask in range(1<<len(edges)):
    db[target]={row for j,row in enumerate(edges) if mask>>j&1}
    if all(r['check'](db)[0] for r in affected):
        assert len(db[target])==3
        models.append(tuple(next(m for m,t,x in db[target] if t==f) for f in forms))
assert set(models)==set(product(R,repeat=3)) and len(models)==64
print('Admitted relations:',len(models),'of',1<<len(edges))
# Generate form-local candidate joins. Find shortest typed paths through
# the actual verb concepts. A missing Euler product is reported separately.
alternatives=next(r['read'] for r in rules if r['id']=='definition-states-one-of-three-forms')
def path(v):
    edges=sorted((t[0],t[1],name) for _,t,name in wordings if len(t)==2 and name in db)
    start,=set(t for s,t,n in edges if n==v and s=='frame-definition')
    todo=deque([(start,[v])]);seen=set()
    while todo:
        x,p=todo.popleft()
        if x=='rotation-matrix':return p
        if x in seen:continue
        seen.add(x)
        for s,t,n in edges:
            if isa(x,s):todo.append((t,p+[n]))
    return None
paths={v:path(v) for v in alternatives}
print('Shortest available paths:',paths)
assert [v for v,p in paths.items() if not p]==['statesEulerAngle']
# The one extra primitive supplied by the source oracle. Only the TK
# record has the slot order. The unordered states predicate cannot recover it.
relation('orderedProduct',[('A',1)])
paths['statesEulerAngle']=['orderedProduct']
def join(p,f):
    vals={d for t,d in db['hasFrameDefinition'] if t==f}
    for v in p: vals={b for a,b in db[v] if a in vals}
    return vals
clauses=[]
for v,p in paths.items():
    for i,f in enumerate(forms):
        vals=join(p,f)
        if vals:
            m,=vals
            clauses.append((i,m,p))
clauses.sort()
assert len(clauses)==3
reference=(1,1,1)
def survivors(cs):return [row for row in models if all(row[i]==m for i,m,p in cs)]
results=[]
for n in range(len(clauses)+1):
    for cs in combinations(clauses,n):
        left=survivors(cs)
        assert reference in left
        results.append(dict(bindings=[forms[i] for i,m,p in cs],admitted=len(left),example=next((x for x in left if x!=reference),None)))
assert [x['admitted'] for x in results]==[64,16,16,16,4,4,4,1]
for i,m,p in clauses:
    bad=tuple(3 if j==i else 1 for j in range(3))
    assert bad in survivors([c for c in clauses if c[0]!=i])
    relation(target,[(v,f,X) for v,f in zip(bad,forms)])
    assert all(r['check'](db)[0] for r in rules)
    print('Omit',forms[i],'all 48 pass, conversion indices',bad,'Z of X changes from -1 to +1')
write('repairs.json',dict(paths=paths,subsets=results,unit='one implication per form',
    query='TK to RELATIVE with declared record and decoders fixed',models=models))
print('Subsets by size, surviving assignments:',[x['admitted'] for x in results])
# Deliberately make the consequent false, one rule at a time. Keep
# quantified ranges fixed for these interpreter tests. A change can
# violate multiple rules. No independence inference is made from that.
relation(target,[(1,t,X) for t in forms])
controls=[]
for r in rules:
    name=r['id']
    def change(key,row,add=True):
        assert key in r['read']
        return key,db[key]|{row} if add else db[key]-{row}
    if name=='coordinate-rotation-is-not-vector-rotation': key,changed=change('is:vector-rotation',(3,))
    elif name=='spice-quaternion-is-not-engineering-quaternion': key,changed=change('is:engineering-quaternion',(('S',0),))
    elif name=='inertial-frame-is-not-fixed-offset-frame':key,changed=change('is:fixed-offset-frame',(X,))
    elif name=='one-style-per-quaternion': key,changed=change('isOfStyle',(('S',0),'E'))
    elif name=='matrix-form-excludes-quaternion-form':key,changed=change('statesQuaternion',('M',('S',1)))
    elif name=='matrix-form-excludes-angle-form':key,changed=change('statesEulerAngle',('M',0))
    elif name=='quaternion-form-excludes-angle-form':key,changed=change('statesEulerAngle',('Q',0))
    elif name=='angle-form-states-three-angles':key,changed=change('statesEulerAngle',('A',0),False)
    elif name=='negative-represents-the-same-matrix':key,changed=change('representsMatrix',(('S',0),0),False)
    elif name=='equivalent-quaternions-represent-the-same-matrix':key,changed=change('representsMatrix',(('S',0),0),False)
    elif name=='quaternion-product-represents-matrix-product': key,changed=change('representsMatrix',(('S',1),1),False)
    elif name=='quaternion-product-represents-composition':key,changed=change('representsRotation',(('S',1),1),False)
    else:
        key=next(k for k in r['read'] if not r['check']({**db,k:set()})[0])
        changed=set()
    assert not r['check']({**db,key:changed})[0],name
    controls.append(dict(id=name,relation=key))
write('negative.json',controls)
print('Rule-specific negative controls rejected',len(controls))
(out/'models.csv').write_text(''.join(','.join(map(str,row))+'\n' for row in models))
