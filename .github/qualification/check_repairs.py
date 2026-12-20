"""Render and reparse the generated joins. These are proposals, not SBVR tool approvals."""
from discover import *
wordings.add(('@ has ordered product @',('frame-definition','rotation-matrix'),'orderedProduct'))
texts=[]
for i,m,p in clauses:
    ns=['fixed offset frame','relative frame','frame definition','rotation matrix']
    parts=['the fixed offset frame is offset from the relative frame','the fixed offset frame has the frame definition']
    x='frame definition'
    for pred in p:
        (pattern,types),=[(s,t) for s,t,name in wordings if pred==name]
        y={'rotation-matrix':'rotation matrix','spice-quaternion':'SPICE quaternion'}[types[1]]
        if y not in ns:ns.append(y)
        parts.append(pattern.replace('@','the '+x,1).replace('@','the '+y,1))
        x=y
    assert x=='rotation matrix'
    texts.append('it is necessary that '+''.join('each '+n+', ' for n in ns)+'if '+' and '.join(parts)+
        ', then the rotation matrix converts vectors from the fixed offset frame to the relative frame')
(out/'proposed.txt').write_text('\n\n'.join(texts)+'\n')
links=[compile_rule(t)[0] for t in texts]
for row in models:
    relation(target,[(v,f,X) for v,f in zip(row,forms)])
    for n,test in enumerate(links):
        valid,active=test(db)
        assert active==1 and valid==(row[n]==1),(row,n,valid,active)
# Check all four possible supplied rotations in each slot. Each form can
# disagree with either other form. No global equality of three frames is assumed.
for inputs in product(R,repeat=3):
    relation('statesMatrix',[('M',inputs[0])])
    relation('statesQuaternion',[('Q',('S',inputs[1]))])
    relation('orderedProduct',[('A',inputs[2])])
    for j,p in enumerate([c[2] for c in clauses]):
        assert join(p,forms[j])=={inputs[j]}
    # Enumerate the four outputs per frame independently. Each link sees
    # one frame. Check after replacing either other answer as a control.
    for row in [inputs]+[inputs[:i]+(k,)+inputs[i+1:] for i in range(3) for k in R if k!=inputs[i]]:
        relation(target,[(v,f,X) for v,f in zip(row,forms)])
        for j,q in enumerate(links):
            assert q(db)==(inputs[j]==row[j],1)
print('All three proposed clauses reparsed. Checked all 64 original models and 640 mixed cases.')
