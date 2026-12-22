from itertools import permutations,combinations
from collections import Counter
def trace(s,gs):
 a=[]
 for p,z in zip(gs,'XYZQ'):
    b=max(s.count(i+j) for i,j in zip(s,s[1:]));n=s.count(p)
    if n!=b:return []
    a.append(n);s=s.replace(p,z)
 return a
def test(W,G,O):
 for k in range(len(W)):
    for w in permutations(W):
        for cuts in combinations(range(len(W)-1),k):
            s=''.join(x+(str(i) if i in cuts else '') for i,x in enumerate(w))
            if trace(s,G)!=[4,2,2]:continue
            t=s.replace(G[0],'X').replace(G[1],'Y').replace(G[2],'Z')
            if max(t.count(i+j) for i,j in zip(t,t[1:]))!=1:continue
            for gs in permutations(O):
                if trace(s,gs)==[4]*4:
                    print(s,len(s),gs,t,t[:2]);return
test(['bdba','caea','bacabd','bdeaba','cabdea','eabaca'],['ab','ac','de'],['ba','bd','ca','ea'])
test(['bc','aabcba','babdaa','bcbabd','bdaabc','bdbaaa'],['ab','cb','da'],['aa','ba','bc','bd'])
