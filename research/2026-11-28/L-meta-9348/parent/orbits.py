import re
from pathlib import Path
from functools import lru_cache
from itertools import combinations
d=Path(__file__).parent
rows=[int(x) for x in re.search(r'\[([0-9, ]{100,})\]',(d/'NearCover.lean').read_text())[1].split(',')]
n=len(rows);M=(1<<n)-1
rot=lambda x,s: ((x<<s)&M)|(x>>(n-s))
assert n==21 and all(rot(rows[0],i)==r for i,r in enumerate(rows))
Z=[M^r for r in rows]
ys={M}
for r in Z:ys.update({y&r for y in ys})
rects=[]
for y in sorted(ys-{0}):
 x=sum(1<<i for i in range(n) if Z[i]&y==y)
 if x:rects.append((x,y))
def cells(x,y):return {(i,j) for i in range(n) if x>>i&1 for j in range(n) if y>>j&1}
def group(step):
 reps=sorted({(i%step,(j-i)%n) for i in range(n) for j in range(n) if Z[i]>>j&1})
 index={c:i for i,c in enumerate(reps)}
 full=(1<<len(reps))-1;allorb={}
 for x,y in rects:
  orbit=frozenset((rot(x,i),rot(y,i)) for i in range(0,n,step));r=min(orbit)
  if r in allorb:continue
  cov=sum(1<<k for k in {index[i%step,(j-i)%n] for i,j in cells(*r)});allorb[r]=(len(orbit),cov,orbit)
 opts=list(allorb.values());unique={}
 for k,v,o in opts:
  if v not in unique or k<unique[v][0]:unique[v]=(k,o)
 opts=sorted([(k,v,o) for v,(k,o) in unique.items()],key=lambda v:(v[0],-v[1].bit_count()))
 print('group',n//step,'maximal rectangles',len(rects),'distinct orbit coverage',len(opts),'cost distribution',[(k,sum(1 for j,_,_ in opts if j==k)) for k in sorted({x[0] for x in opts})],flush=True)
 return opts,full
def solve(opts,full,budget):
 by=[[i for i,(_,v,_) in enumerate(opts) if v>>j&1] for j in range(full.bit_length())]
 @lru_cache(500000)
 def rec(rem,b):
  if not rem:return ()
  if b==0:return None
  viable=[(sum(opts[i][0]<=b for i in by[j]),j) for j in range(len(by)) if rem>>j&1];_,j=min(viable)
  for i in by[j]:
   k,v,_=opts[i]
   if k<=b:
    out=rec(rem&~v,b-k)
    if out is not None:return (i,)+out
  return None
 o=rec(full,budget)
 print('budget',budget,'subproblems',rec.cache_info(),'found',o is not None,flush=True)
 if o is None:return
 xs=[p for i in o for p in sorted(opts[i][2])]
 assert set.union(*(cells(x,y) for x,y in xs))=={(i,j) for i in range(n) for j in range(n) if Z[i]>>j&1}
 (d/f'orbit-{len(xs)}.txt').write_text(''.join(f'{x} {y}\n' for x,y in xs))
if __name__=='__main__':
 opts,f=group(3);solve(opts,f,14)
