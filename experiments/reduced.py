from caps import *
from collections import Counter
from itertools import combinations_with_replacement as CW
import flow
def targets(g):
    letters=set(g)-set('XY')
    pairs=sorted(a+b for a,b in product(letters|{'*'},repeat=2) if a==g[1] or b==g[0] or a==g[3] or b==g[2] or a==g[5] or b==g[4] or a+b in [g[:2],g[2:4],g[4:]])
    t={k:tuple(sorted(cap(g,*k))) for k in pairs}
    opts={}
    for k,v in t.items():opts.setdefault(v,[]).append(k)
    for ww in CW(sorted(opts),4):
        if run(ww)[0]>=.56249999:continue
        for ss in product(*(opts[q] for q in ww)):
            if any(a>b and t[a]==t[b] for a,b in zip(ss,ss[1:])):continue
            if len(set(ss))<4:continue
            if not letters.issubset(''.join(ss)):continue
            if '*' in ''.join(ss):continue
            yield tuple(sorted(ss))
def schedules():
    for raw in product('abcdeXY',repeat=6):
        if not canonical(raw):continue
        g=''.join(raw)
        if g[2] not in g[:2]+'X' and g[3] not in g[:2]+'X': continue
        if len(set((g[:2],g[2:4],g[4:])))<3:continue
        yield g
if __name__=='__main__':
    count=Counter();n=0;best=1
    for g in schedules():
        if len(set(g)-set('XY'))>3:continue
        for ww in targets(g):
            r=flow.solve([g[:2],g[2:4],g[4:]],ww)
            if r<best-1e-8:
                best=r;print('best',g,ww,r,flush=True)
            n+=1;count[g[:4]]+=1
        if n//200>(n-count[g[:4]])//200:print(n,g,flush=True)
    print(n,count)
