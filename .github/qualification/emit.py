"""Compile the ground expression DAG to Lean. Bit i is valuation i.
The SAT solver supplies input atoms only. Lean computes the rule outputs."""
from rel import *
# Across the two scopes use one countermodel per independent requirement.
# The remaining row is a positive control.
keep=({29} if scope=='thin' else set(range(48))-{29})
mask=sum(1<<i for i in keep)
values={i:(full if i==17 else witnesses[i]) for i in keep}
prefix=scope.title()
src=['import Std','noncomputable section','namespace RuleAudit.'+prefix,'set_option maxRecDepth 8192']
cache={}
def expression(a,op,b):
    key=(a,op,b)
    if key not in cache:
        tag='g'+str(len(cache))
        src.append(f'def {tag} : Nat := {a} {op} {b}')
        cache[key]=tag
    return cache[key]
def conjunction(cs):
    if len(cs)==1:return cs[0]
    m=len(cs)//2
    return expression(conjunction(cs[:m]),'&&&',conjunction(cs[m:]))
# Hash cons identical operations without evaluating compound terms.
@lru_cache(None)
def source(a):
    if a<0:return expression(str(mask),'^^^',source(-a))
    if a in circuit:return conjunction([source(x) for x in circuit[a]])
    return str(sum(1<<i for i,v in values.items() if a in v))
for j,g in enumerate(gates):
    nm=source(g)
    src.append('-- '+ids[j])
    src.append(f'def r{j} : Nat := {nm}')
    target=mask if j==17 else mask & ~(1<<j)
    src.append(f'theorem checked{j} : r{j} = {target} := by decide +kernel')
src.append('end RuleAudit.'+prefix)
(out/(prefix+'.lean')).write_text('\n'.join(src)+'\n')
print('DAG nodes',len(cache))
