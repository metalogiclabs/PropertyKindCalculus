from pathlib import Path
import sys
src = Path(sys.argv[1])
stack = []
names = []
for line in src.read_text().splitlines():
    if line.startswith('namespace '):
        stack.append(line.split()[1])
    if line.startswith('end '):
        assert line.split()[1] == stack.pop()
    if line.startswith('theorem '):
        names.append('.'.join(stack + [line.split()[1]]))
assert names and not stack
with src.open("a") as f:
    for name in names:
        print("\n#print axioms",name,file=f)
print(src,len(names),"theorems")
