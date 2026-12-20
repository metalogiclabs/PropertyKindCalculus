"""Compose the six pinned proposals on the checkout, keeping all imports."""
import subprocess as s,os,json,sys,tempfile
from pathlib import Path
q=Path(__file__).resolve().parent
pins=json.loads((q/'pins.json').read_text())
def git(*args,env=None):
    return s.check_output(['git',*args],env=env).decode().strip()
base='e357962fa29648ac0dd1b6776805586a9da84d5c'
assert git('rev-parse','HEAD^{tree}')=='08ea3a1c040d9da151dcb7e9a94eb6d8eff5d4fd'
seen={}
with tempfile.TemporaryDirectory() as tmp:
    for n,pin in pins.items():
        e=dict(os.environ,GIT_INDEX_FILE=tmp+'/index')
        git('read-tree','HEAD',env=e)
        if '--online' in sys.argv:
            git('fetch','-q','--no-tags','--depth=1','https://github.com/nasa-jpl/PropertyKindCalculus.git','refs/pull/'+n+'/head')
            assert git('rev-parse','FETCH_HEAD')==pin
            (q/(n+'.patch')).write_bytes(s.check_output(['git','diff','--binary','HEAD',pin]))
        git('apply','--cached',str(q/(n+'.patch')),env=e)
        tree=git('write-tree',env=e)
        if '--online' in sys.argv:
            assert git('rev-parse','FETCH_HEAD^{tree}')==tree,(n,tree,git('rev-parse','FETCH_HEAD^{tree}'))
        print(n,pin,tree,flush=True)
        seen[n]={k:git('rev-parse',tree+':'+k) for k in git('diff','--name-only','HEAD',tree).splitlines()}
    assert all(seen['152'][k]==v for k,v in seen['151'].items())
for n in ['147','148','150','152','153']:
    opts=['--exclude=PropertyKindCalculus.lean','--exclude=tests/PropertyKindCalculus/Tests/Core.lean']
    git('apply','--index',*opts,str(q/(n+'.patch')))
for k in ['PropertyKindCalculus.lean','tests/PropertyKindCalculus/Tests/Core.lean']:
    f=Path(k)
    lines=f.read_text().splitlines()
    for n,changes in seen.items():
        if k not in changes:continue
        alt=git('cat-file','blob',changes[k]).splitlines()
        for j,l in enumerate(alt):
            if l not in lines:
                assert l.startswith('public import ') and alt[j-1] in lines
                lines.insert(lines.index(alt[j-1])+1,l)
    f.write_text('\n'.join(lines)+'\n')
    git('add',k)
print('joined',git('write-tree'))
