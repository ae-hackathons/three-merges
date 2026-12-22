"""Search fixed rule schedules by circulations in a scanning automaton.
Floating-point search only. The proof modules import no search results."""
from collections import Counter
from functools import lru_cache
from itertools import product
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from fractions import Fraction
from time import time
EMPTY = (('',False,False),)*4

def transition(g,state,word):
    # last symbol, odd parity of its current run, pending left operand
    state=list(state)
    counts=Counter()
    def push(i,x):
        a,odd,hold=state[i]
        if a and (a!=x or odd):counts[i,a+x]+=1
        publish=[]
        if i<3:
            if hold and x==g[i][1]:
                publish.append('XYZ'[i]);hold=False
            else:
                if hold:publish.append(a)
                hold=x==g[i][0]
                if not hold:publish.append(x)
        state[i]=(x,a!=x or not odd,hold)
        for out in publish:push(i+1,out)
    if word=='|':
        for i in range(3):
            a,_,hold=state[i]
            if hold:push(i+1,a)
        return EMPTY,counts
    for x in word:push(0,x)
    return tuple(state),counts

def graph(g,words):
    start=[EMPTY];seen={EMPTY:0}
    tokens=sorted(set(''.join([*words,*g]))-set('XYZ'))+list(words)+['|']
    edges=[];scores={}
    for idx,state in enumerate(start):
        for tok in tokens:
            dst,stats=transition(g,state,tok)
            if dst not in seen:
                seen[dst]=len(start);start.append(dst)
            j=seen[dst]
            if j==idx and tok=='|':continue
            edges.append((idx,j,tok))
            for key,x in stats.items():scores.setdefault(key,[]).append((len(edges)-1,x))
    return edges,scores,len(start)

def solve(g,words,detail=False):
    assert all(len(p)==2 for p in g) and len(g)==3
    edges,scores,ns=graph(g,words)
    n=len(edges)
    mat=[]
    for e,(i,j,tok) in enumerate(edges):
        mat.extend([(i,e,1),(j,e,-1),(ns,e,len(tok)-1)])
    for i,p in enumerate(g):
        mat.extend((ns+1+i,e,x) for e,x in scores.get((i,p),[]))
        mat.append((ns+1+i,n+i,-1))
    ne=ns+4
    for k,((i,p),row) in enumerate(scores.items()):
        mat.extend((ne+k,e,x) for e,x in row)
        mat.append((ne+k,n+i,-1))
    r,c,v=zip(*mat)
    M=coo_matrix((v,(r,c)),shape=(ne+len(scores),n+4)).tocsr()
    res=linprog([0]*n+[1]*4,M[ne:],[0]*len(scores),M[:ne],[0]*ns+[1,0,0,0],method='highs')
    if not res.success:
        assert res.status==2
        return 1
    if detail:
        print(g,words,ns,n,Fraction(res.fun).limit_denominator(100000),[str(Fraction(v).limit_denominator(10000)) for v in res.x[-4:]],flush=True)
    return res.fun

def check(s,g):
    cur=s
    scores={}
    for i in range(4):
        for a,b in zip(cur,cur[1:]):scores[i,a+b]=cur.count(a+b)
        if i<3:cur=cur.replace(g[i],'XYZ'[i])
    state=EMPTY;counts=Counter()
    for x in s+'|':
        state,stats=transition(g,state,x)
        counts+=stats
    assert counts==scores,(s,g,counts,scores)

if __name__=='__main__':
    schedules=[('aa bb cc','ab ac ba ca'),('ab bc Xb','ba bb bc ca'),('ab bc Xb','ab ba bb ca'),('aa ab bc','aa ab ba ca'),('ab ca aX','aa ba bc ca'),('ab Xc cd','ba bc ca da'),('ab cb da','aa ba bc bd'),('ab ac de','ba bd ca ea'),('aa ab Xb','aa aaa ab ba'),('ab ba XX','ab ba abc cba')]
    for g,o in schedules:
        g=g.split();o=o.split()
        for w in product('abc',repeat=6):check(''.join(w),g)
        solve(g,o,True)
