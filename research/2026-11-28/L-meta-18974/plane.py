from pathlib import Path
from itertools import combinations
W=Path(__file__).resolve().parent
M=8191
D=(0,1,3,9)
seeds=[67117057,67239937,67100672,25018369,7962627,24444933,7405575,6815755,23330829,5799955,22282261,21757977,19988517,19415081,6619269,2179233]
def cell(i):return [(i+d)%13 for d in D]
def support(xs):return sum(1<<t for t in set(xs))
def perm(x,a,b,flip):
 P=(x>>13 if flip else x)&M;L=(x if flip else x>>13)&M
 tr=lambda side:support(i for i in range(13) if side>>(a*(-i if flip else i)+b)%13&1)
 return tr(P)|(tr(L)<<13)
orb=[{perm(x,a,b,flip) for a in (1,3,9) for b in range(13) for flip in (0,1)} for x in seeds]
pos=set.union(*orb[:2]);neg=set.union(*orb[2:])
lpts=[support(cell(l)) for l in range(13)]
def adj(P):return support(i for i,Z in enumerate(lpts) if Z&P)
def closed(P):
 L=M^adj(P);pp=M^support(i for i in range(13) if any(L>>l&1 and i in cell(l) for l in range(13)))
 return pp|(L<<13)
if __name__=='__main__':
 maxindep={closed(x) for x in range(8192)}
 print('class orbit sizes',[len(o) for o in orb]);print('distinct positives/negatives/full maximal negatives/uncovered',len(pos),len(neg),len(maxindep),len(maxindep-neg))
 print('raw absent',len(neg-maxindep), 'wrong positives',set(pos)-{(1<<i)|(1<<(13+l)) for l in range(13) for i in cell(l)})
 for v in sorted(maxindep-neg)[:25]:print(v,[i for i in range(13) if v>>i&1],[l for l in range(13) if v>>(13+l)&1])
