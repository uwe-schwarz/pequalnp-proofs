from pathlib import Path
from math import gcd
from itertools import product
d=Path(__file__).parent
R=[tuple(map(int,l.split()))for l in (d/'maximal.txt').read_text().splitlines()]
lookup={r:i for i,r in enumerate(R)}
B=[1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]
def read(f):
 v=list(map(int,f.read_text().split()))
 return [R[i]for i in v]if len(v)==14 else list(zip(v[::2],v[1::2]))
S=[read(f)for f in d.glob('best-14-*.txt')]+[read(d/'parent/near-polarity-masks.txt')]
res=set()
for swap in (False,True):
 for a in range(21):
  if gcd(a,21)!=1:continue
  for off in range(21):
   def trans(i,j):return ((a*(j if swap else i))%21,(a*(i if swap else j)+off)%21)
   if any((B[i]>>j&1)!=(B[trans(i,j)[0]]>>trans(i,j)[1]&1)for i in range(21)for j in range(21)):continue
   for move in range(21):
    def perm(m,o):
     return sum(1<<((a*i+move+o)%21)for i in range(21)if m>>i&1)
    for s in S:
     res.add(tuple(sorted(lookup[perm(y if swap else x,0),perm(x if swap else y,off)]for x,y in s)))
(d/'pool.txt').write_text(''.join(' '.join(map(str,r))+'\n'for r in sorted(res)))
print('solutions',len(res))
