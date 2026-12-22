"""Exploratory screening for the remaining mixed second step."""
from caps import cap, run, canonical
from flow import solve
from remaining import make
from fractions import Fraction
from itertools import combinations_with_replacement, product

def conditions(g, r):
    x, y, p, q, _, _ = g
    l, k = r
    return r == x+y or l==y or k==x or (p=='X' and l==q) or (q=='X' and k==p)

def cases():
    for start in ['abXa','abXb','abXc','aaXa','aaXb','aabX']:
        for l,r in product('abcdXY',repeat=2):
            g=start+l+r
            if not canonical(g) or l+r in (start[:2],start[2:]): continue
            letters='abcd'
            pairs=[a+b for a,b in product(letters,repeat=2) if conditions(g,a+b)]
            forms={p:tuple(sorted(cap(g,*p))) for p in pairs}
            for choices in combinations_with_replacement(pairs,4):
                # Normalize names absent from the greedy prefix by first occurrence.
                if not canonical(g+''.join(choices)):continue
                if not set('d') <= set(''.join(choices)):continue
                if run(tuple(sorted(forms[k] for k in choices)))[0] >= .562500001: continue
                yield g,choices

if __name__=='__main__':
    tested=set()
    best=1.0
    tried=0
    for g,choices in cases():
        tried+=1
        for words in sorted(set(make(choices))):
            if max(map(len,words))>3 or (g,words) in tested:continue
            tested.add((g,words))
            value=solve((g[:2],g[2:4],g[4:]),words)
            if value<best-1.e-8:
                best=value
                print('best',len(tested),g,words,Fraction(best).limit_denominator(),flush=True)
            if value<.56249999:
                print('candidate',g,words,value,flush=True)
        if len(tested)>=10000:break
    print('screened groups',tried,'tests',len(tested),'minimum',Fraction(best).limit_denominator())
