import numpy as np, itertools as it
from functools import reduce
from pathlib import Path
cs=[(3,4),(4,-3),(-3,4),(-4,-3),(0,5),(5,0),(4,3),(-3,-4),(-5,0),(0,-5)]
axes=[3,1,3,2,1,2]
b=(0,1,2,3,6,7)
def turn(i,j):
 c,s=cs[j]
 return np.array([[[5,0,0],[0,c,s],[0,-s,c]],[[c,0,-s],[0,5,0],[s,0,c]],[[c,s,0],[-s,c,0],[0,0,5]]][axes[i]-1],dtype=object)
def direct(x):return reduce(np.matmul,[turn(i,j) for i,j in enumerate(x)])
B=direct(b)
D=np.array([[direct(b[:i]+(j,)+b[i+1:])@B.T for j in range(10)] for i in range(6)],dtype=object)
orders=list(it.permutations(range(6)))
def setting(n):return tuple(n//10**i%10 for i in range(6))
def score(n,o):
 w=setting(n);v=B[:,0]
 for i in o[::-1]: v=D[i,w[i]]@v
 return v[2]
if __name__=='__main__':
 print(*(B[:,0]/5**6))
 print(*(D.flatten()/5**12))
