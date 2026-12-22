"""Targeted search on shared tokens. No outputs serve as proof inputs."""
from fractions import Fraction
from itertools import product
from flow import solve
from caps import canonical

# Focus on short schedules with potential overlap on both sides.
# X, Y stand for the first and second new token.
seeds = {
    'abba': ['ab ba aa bb'],
    'abbc': ['ab ba bb ca','ba bc bb ca','ab bc bb ca','ba bb bc cb'],
    'aaab': ['aa ab ba ca','aa aa ab ba'],
    'aaba': ['aa ab ba ac','aa aa ab ba'],
    'abXX': ['ab ba aa bb','ab ba bc ca'],
    'abXa': ['ab ba aa bc','ab ba aa ca','ba aa bb ca'],
    'abXb': ['ab ba bb ca','ab ba bc ca','ba bb bc ca'],
    'abXc': ['ab ba bc ca','ba bc ca da','ab bc ca da'],
    'aaXa': ['aa aa ab ba','aa ab ba ac'],
    'aaXb': ['aa ab ba ca','aa ab ba ac'],
    'aabX': ['aa ab ba ca','aa ab ba ac'],
}

def make(pairs, words=()):
    # Repeated junctions are allowed when creating different tokens.
    if not pairs:
        yield words
        return
    for pair in sorted(set(pairs)):
        i=pairs.index(pair)
        l,r=pair
        for a in [l]+[w for w in words if w[-1]==l]:
            for b in [r]+[w for w in words if w[0]==r]:
                if a+b not in words:
                    yield from make(pairs[:i]+pairs[i+1:],tuple(sorted(words+(a+b,))))

def main():
    total=0
    best=1
    for prefix,groups in seeds.items():
        tested=set()
        local=1
        hit=None
        for group in groups:
            pairs=group.split()
            letters=sorted(set(''.join(pairs)+prefix+'XY'))
            choices=sorted(set(make(pairs)))
            for a,b in product(letters,repeat=2):
                g=(prefix[:2],prefix[2:],a+b)
                if not canonical(''.join(g)) or len(set(g))<3: continue
                for w in choices:
                    if len(max(w,key=len))>5 or (g,w) in tested:continue
                    tested.add((g,w))
                    v=solve(g,w)
                    if v<local-1e-8:
                        local=v
                        hit=(g,w)
                    if v<9/16-1e-8:
                        print('candidate',g,w,v,flush=True)
        print(prefix,len(tested),Fraction(local).limit_denominator(),hit,flush=True)
        total+=len(tested)
        best=min(best,local)
    print('total',total,'minimum',Fraction(best).limit_denominator())
if __name__=='__main__':main()
