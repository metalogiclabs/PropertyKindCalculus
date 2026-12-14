"""Exact finite checks for the projection question at PKC 1051483c. Python 3.10+.
No Lean imports. Run with python3 frame_projection.py. Arithmetic uses integers:
each rotation has a common positive denominator d, so R = M/d.
"""
from itertools import permutations, product
from collections import Counter

def require(condition):
    if not condition:
        raise AssertionError("projection check failed")

def multiply(A, B):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*B)) for row in A)

def rotate(M, x):
    return tuple(sum(a*b for a,b in zip(row,x)) for row in M)

def rz(c,s,d):
    return ((c,-s,0),(s,c,0),(0,0,d))

def rx(c,s,d):
    return ((d,0,0),(0,c,-s),(0,s,c))

def proper(M,d):
    require(multiply(M,tuple(zip(*M))) == rz(d*d,0,d*d))
    (a,b,c),(e,f,g),(h,i,j) = M
    require(a*(f*j-g*i)-b*(e*j-g*h)+c*(e*i-f*h)==d**3)

# The two signs of the orbital y-axis have the same radius and same orbital z.
polar = rx(0,1,1)
proper(polar,1)
points = [(0,1,0),(0,-1,0)]
require([v[2] for v in points]==[0,0])
require([rotate(polar,v)[2] for v in points]==[1,-1])
print("polar: source z 0, 0 -> reference z +1, -1")

# All proper signed permutations plus a family of rational third-first-third turns.
rotations = set()
for p in permutations(range(3)):
    inv=sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
    for s in product([-1,1],repeat=3):
        if s[0]*s[1]*s[2] == (-1)**inv:
            rotations.add((tuple(tuple(s[i]*int(j==p[i]) for j in range(3)) for i in range(3)),1))
require(len(rotations)==24)
turns = [(a,b) for a in range(-5,6) for b in range(-5,6) if a*a+b*b==25]
for n,i,w in product(turns,repeat=3):
    M=multiply(rz(*n,5), multiply(rx(*i,5),rz(*w,5)))
    if any(abs(c) not in (0,125) for row in M for c in row):
        rotations.add((M,125))

# Compare an independent partition by observed data against the support of each matrix row.
# The grid includes zero and every basis vector, enough to exhibit every omitted nonzero term.
grid=list(product((-1,0,1),repeat=3))
counts=Counter()
for M,d in rotations:
    proper(M,d)
    output=[rotate(M,v) for v in grid]
    for j,row in enumerate(M):
        for mask in range(8):
            seen={}
            possible=True
            for v,out in zip(grid,output):
                key=tuple(v[k] for k in range(3) if mask & (1<<k))
                if seen.setdefault(key,out[j])!=out[j]:
                    possible=False
                    break
            require(possible == all(c==0 or mask & (1<<k) for k,c in enumerate(row)))
            counts['recoverable' if possible else 'ambiguous']+=1
        identity=all(out[j]==d*v[j] for v,out in zip(grid,output))
        require(identity == all(c==d*int(k==j) for k,c in enumerate(row)))
        counts['unchanged' if identity else 'changed']+=1
print(len(rotations),'distinct proper rotations')
print('recovery checks:',counts['recoverable']+counts['ambiguous'],dict(counts))
