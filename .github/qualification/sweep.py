import csv,itertools
assert __debug__
seen=set()
for row in csv.reader(open('sweep.csv')):
    i,b,c,e,*ts=map(int,row)
    assert (i,b,c) not in seen
    seen.add((i,b,c))
    # Enumerate actual sets of compatible readings and every permitted subset.
    def hits(h,t,n):
        x=(2*((i >> (2*(3*h+t)))&3)+1)*(1 if h==0 else -1)
        return set(range(-1-n,2+n)).isdisjoint(range(x-h-n,x+h+n+1))
    possible=[(n,-k,set(u)) for n in range(c+1) for k in range(b+1)
              for u in itertools.combinations(range(3),k)
              if all(any(hits(h,t,n) for t in u) for h in (0,1))]
    if possible:
        assert (e,-len(ts))==max((n,l) for n,l,u in possible)
        assert (e,-len(ts),set(ts)) in possible
    else:
        assert e==-1 and not ts
assert seen==set(itertools.product(range(4096),range(4),(1,4)))
print(len(seen),'independent exhaustive optimality checks passed')
