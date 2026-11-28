from itertools import combinations,permutations,product
from collections import Counter
from pathlib import Path
D=Path(__file__).parent
ALL=(1<<16)-1
G=sum(1<<(4*i+j) for i in range(4) for j in range(4) if j!=i)
def covers():
    rect=[]
    for a in range(1,16):
        for b in range(1,16):
            if a&b:continue
            m=sum(1<<(4*i+j) for i in range(4) if a>>i&1 for j in range(4) if b>>j&1)
            rect.append((a,b,m))
    print('rectangles',len(rect))
    data=[]
    for rr in combinations(rect,4):
        if rr[0][2]|rr[1][2]|rr[2][2]|rr[3][2]!=G:continue
        l=tuple(sum(1<<k for k,r in enumerate(rr) if r[0]>>i&1) for i in range(4))
        r=tuple(sum(1<<k for k,r in enumerate(rr) if r[1]>>i&1) for i in range(4))
        data.append((l,r))
    print('full covers',len(data))
    return data
if __name__=='__main__':
    def rep(m,s):return sum(1<<s[k] for k in range(4) if m>>k&1)
    sig=set()
    for l,r in covers():
        for s in permutations(range(4)):
            ll=tuple(sorted(rep(x,s) for x in l));rr=tuple(sorted(rep(x,s) for x in r))
            sig.add((ll,rr))
    print('templates',len(sig));print(Counter(sum(x.bit_count()>1 for x in (*a,*b)) for a,b in sig))
    (D/'templates.dat').write_text(''.join(' '.join(map(str,(*x,*y)))+'\n' for x,y in sorted(sig)))
