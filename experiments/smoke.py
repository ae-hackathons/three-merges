"""Exhaustive short-string check. The comparator may take any disjoint subset."""
from functools import lru_cache
from itertools import product
from fractions import Fraction
from collections import Counter
def match(s,p):
    i=0
    while i+1<len(s):
        if s[i:i+2]==p:
            yield i
            i+=2
        else:i+=1
def partial(indices):
    if not indices:yield ();return
    yield from partial(indices[1:])
    i=indices[0]
    for t in partial([j for j in indices if j>i+1]):yield (i,)+t
def move(s,q):
    return tuple(max(s)+1 if i in q else x for i,x in enumerate(s) if i-1 not in q)
def options(s):
    p=set(zip(s,s[1:]))
    return [(len(q),move(s,q)) for u in p if (q:=tuple(match(s,u)))]
@lru_cache(None)
def opt(s,k):
    if not k or len(s)<2:return 0
    if k==1:return max(x for x,_ in options(s))
    return max(len(q)+opt(move(s,q),k-1) for p in set(zip(s,s[1:])) for q in partial([i for i in range(len(s)-1) if s[i:i+2]==p]) if q)
def greedy(s,k):
    if k==0 or len(s)<2:yield (0,)*k;return
    ops=options(s); best=max(a for a,_ in ops)
    for a,t in ops:
        if a==best:
            for q in greedy(t,k-1):yield (a,)+q
if __name__=='__main__':
    for m,L in [(2,11),(3,8)]:
        runs=words=0;low=Fraction(1)
        for l in range(2,L+1):
            for s in product(range(m),repeat=l):
                words+=1;v=opt(s,4)
                for a,b,c,d in greedy(s,4):
                    runs+=1
                    assert v<=min(4*a,a+3*min(2*b,b+2*c,b+c+2*d)), (s,v,a,b,c,d)
                    assert v<=3*a+b+c
                    assert v<=a+3*b+3*c+4*d or v<=3*a
                    assert v<=2*(a+b+c+d)
                    low=min(low,Fraction(a+b+c+d,v))
        print(m,L,words,runs,low,flush=True)
        opt.cache_clear()
