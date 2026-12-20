import os, re, subprocess
from pathlib import Path
out = Path('.replay').resolve()
out.mkdir(exist_ok=True)
os.environ['LEAN_PATH'] = str(out)
seen = set()
def build(m):
    if m in seen or not m.startswith('PropertyKindCalculus'):
        return
    path = m.replace('.', '/') + '.lean'
    src, = [p for p in [Path(path), *Path('.').glob('*/'+path)] if p.exists()]
    for dep in re.findall(r'^(?:(?:public|meta) )*import (?:all )?([\w.]+)',src.read_text(),re.M):
        build(dep)
    root = src.parents[len(m.split('.'))-1]
    obj = out/Path(path).with_suffix('.olean')
    obj.parent.mkdir(parents=True,exist_ok=True)
    flags = ['-DautoImplicit=false','-DrelaxedAutoImplicit=false']
    if m.endswith(('FrameAgreement','Conformance','TKConversion')) or m in ['PropertyKindCalculus', 'PropertyKindCalculus.Tests.Core']:
        flags.append('-DwarningAsError=true')
    print(len(seen)+1, src,flush=True)
    subprocess.run(['lean','-j2','-R',str(root),*flags,'-o',str(obj),str(src)], check=True)
    seen.add(m)
build('PropertyKindCalculus.Tests.Core.TKConversion')
