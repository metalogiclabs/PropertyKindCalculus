"""In a disposable build checkout, omit the private review dependency only."""
from pathlib import Path
import json

config = Path("lakefile.lean")
manifest = Path("lake-manifest.json")
data = json.loads(manifest.read_text())
prov, = (p for p in data['packages'] if p['name'] == 'prov')
if prov['rev'] != '28f147a683296053d96ce242c16b9c1c6d3b6ae8':
    raise SystemExit("Unexpected review dependency")
require = '''require prov from git
  "https://github.com/Open-MBEE/prov.lean.git" @
  "v0.14.0"'''
src = config.read_text()
if src.count(require) != 1:
    raise SystemExit("Unexpected root dependency declaration")
config.write_text(src.replace(require, ""))
data['packages'].remove(prov)
manifest.write_text(json.dumps(data,indent=2)+'\n')
print("Removed only prov from this build checkout. Retained", len(data['packages']), "pins.")
