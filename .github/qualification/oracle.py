"""CSPICE check for the frame-level interpretation and the Euler slot issue."""
import numpy as np
import spiceypy as sp
from itertools import permutations
from math import pi,sqrt
assert __debug__
def tk(spec,lines):
    sp.kclear()
    try:
        sp.lmpool(["FRAME_1234567_NAME = 'PROBE'", "TKFRAME_1234567_RELATIVE = 'J2000'",
                   "TKFRAME_1234567_SPEC = '"+spec+"'"]+['TKFRAME_1234567_'+x for x in lines])
        m,base=sp.tkfram(1234567)
        assert base==1
        return m
    finally:sp.kclear()
def num(x):return ' '.join(format(float(t),'.17g') for t in x)
def matrix(m):return tk('MATRIX',['MATRIX = ( '+num(m.T.flat)+' )'])
def quat(q):return tk('QUATERNION',['Q = ( '+num(q)+' )'])
def ang(steps):
    a,b=zip(*steps)
    return tk('ANGLES',['ANGLES = ( '+num(a)+' )','AXES = ( '+num(b)+' )',"UNITS = 'DEGREES'"])
Y=np.array([[0,0,1],[0,1,0],[-1,0,0]])
Z=np.array([[0,1,0],[-1,0,0],[0,0,1]])
X=np.array([[1,0,0],[0,0,1],[0,-1,0]])
turns=[(90,3),(90,1),(-90,3)]
steps=dict(zip(turns,[Z,X,Z.T]))
def exact(seq):
    a,b,c=[steps[t] for t in seq]
    return a@b@c
assert np.array_equal(exact(turns),Y) and np.array_equal(exact(turns[::-1]),Y.T)
errors=[]
def check(actual,expected):
    err=np.max(abs(actual-expected))
    assert err<1e-13
    errors.append(err)
for k in range(4):
    m=np.linalg.matrix_power(Y,k)
    q=np.array([np.cos(pi*k/4),0,np.sin(pi*k/4),0])
    check(matrix(m),m);check(quat(q),m);check(quat(-q),m)
    check(ang([(90,3),(90*k,1),(-90,3)]),m)
for order in permutations(turns):
    a,i=zip(*order)
    check(ang(order),exact(order))
    check(sp.eul2m(*np.deg2rad(a),*i),exact(order))
for steps0 in [[(0,3)]*3,[(90,1)]*3]:
    check(ang(steps0),np.eye(3) if steps0[0][0]==0 else X.T)
print(sp.tkvrsn('TOOLKIT'),len(errors),'matrix comparisons, max error',max(errors))
print('Z of +X with the same three occurrences in opposite orders',ang(turns)[2,0],ang(turns[::-1])[2,0])
