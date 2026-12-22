"""Test promising overlaps with composite competitor tokens."""
from flow import solve
from comp import run
from itertools import chain
from time import time
cases=[('abbcXb',['ba','bb','bc','ca']),('abbcXb',['ab','ba','bb','ca']),('aaabbc',['aa','ab','ba','ca']),('abcaac',['aa','ab','ba','bc']),('abbcda',['ab','ba','bb','ca']),('aaXbac',['aa','ab','ba','ca']),('abacde',['ba','bd','ca','ea']),('abcbda',['aa','ba','bc','bd']),('abXccd',['ba','bc','ca','da']),('abXacc',['ab','ba','bc','ca']),('abaacd',['aa','ab','ba','da']),('abbbcc',['ab','ba','bb','bc']),('abXcba',['ab','ba','bc','ca']),('abbcXb',['ba','bc','bb','ca']),('aabacb',['aa','ab','ac','ba']),('abXXcd',['ab','ba','bc','da'])]
visited=set()
best=1.0
for g,ps in cases:
    acts=[g[:2],g[2:4],g[4:]]
    for ww in sorted(run(g,ps)):
        if (g,ww) in visited:continue
        visited.add((g,ww))
        r=solve(acts,ww)
        if r<best-1.e-8:
            best=r;print('best',acts,ww,best,flush=True)
    print(len(visited),g,flush=True)
print('done',len(visited),best)
