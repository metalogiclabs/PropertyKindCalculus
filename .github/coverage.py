import re,sys
from pathlib import Path
def rules(d):
 return set(re.findall(r'^      - id: (\S+)',Path('requirements/naif/domains/'+d+'/requirements.yaml').read_text(),re.M))
table=Path('requirements/naif/README.md').read_text()
a=set(re.findall(r'`([a-z-]+)`',next(l for l in table.splitlines() if l.startswith('| A. Rotation matrices')).split('|')[2]))-{'rotation'}
assert a<=rules('rotation')
c=rules('quaternion')
assert (len(a),len(c))==(7,19)
obs=set()
proofs=set()
for l in sys.stdin:
 if l.startswith('TAG '):
  _,slug,role,name=l.split()
  assert role in ('specifies','proves')
  obs.add(slug)
 if l.startswith('PROOF '): proofs.add(l.split()[1])
assert obs==a|c,obs^(a|c)
assert all('PropertyKindCalculus.'+n in proofs for n in ['SpiceQuaternion.rotation_has_two_quaternions','SpiceQuaternion.same_matrix','SpiceQuaternion.exists_representative','EngineeringQuaternion.product_iff','RotationMatrix.right_handed'])
print(f'A {len(a)}/{len(a)} C {len(c)}/{len(c)}. {len(proofs)} public theorems in checked namespaces.')
