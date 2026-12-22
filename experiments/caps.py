from functools import lru_cache
from itertools import product
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def canonical(g):
    seq='';m=97
    for i,c in enumerate(g):
        if c in 'XY':
            if i<2 or i<4 and c=='Y':return False
        elif ord(c)>m:return False
        else:m=max(m,ord(c)+1)
    return True
def cap(g,u,v,i=0):
    if i==3:return {(0,0,0,1)}
    s={tuple(int(i==j) for j in range(4))}
    x,y=g[2*i:2*i+2]
    if (u,v)==(x,y) or (u,v)==(y,x):return s
    z='XYZ'[i]
    b=cap(g,u,v,i+1)
    if u==y or v==x:
        c=cap(g,z if u==y else u,z if v==x else v,i+1)
        b={tuple(m+n for m,n in zip(p,q)) for p in b for q in c}
    return b|s
def best(g,pairs):
    W=sorted([sorted(cap(g,u,v)) for u,v in pairs])
    return run(tuple(map(tuple,W)))
@lru_cache(None)
def run(W):
    M=[]
    for j,l in enumerate(W):
        for row in l:
            M.append([-v for v in row]+[int(i==j) for i in range(4)])
    for j in range(3):M.append([int(i==j+1)-int(i==j) for i in range(8)])
    res=linprog([1]*4+[0]*4,M,np.zeros(len(M)),[[0]*4+[1]*4],[1])
    return res.fun,[str(F(v).limit_denominator()) for v in res.x]
