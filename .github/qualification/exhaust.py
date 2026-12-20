from itertools import combinations
from pathlib import Path
from collections import Counter
tests=range(4)
suites=[sum(1<<j for j in us) for n in range(5) for us in combinations(tests,n)]
out=Path("suites.bin").read_bytes()
assert len(out)==65536
freq=Counter()
for m,answer in enumerate(out):
    rows=[m>>k&15 for k in [0,4,8,12]]
    ok=[s for s in suites if all(s&r for r in rows)]
    assert (answer in ok and answer.bit_count()==ok[0].bit_count()) if ok else answer==255
    freq['blind' if answer==255 else answer.bit_count()]+=1
print("all 65536 four-by-four outcomes agree with exhaustive subset enumeration",freq)
