from blocks import *
from itertools import product
from collections import Counter
def pin(m,rep):
 points=sum(1<<(x-6)for x in rep)
 labs,ps,ns,g=data(points,m,twin=False)
 return labs,ps,ns
jobs=[]; stats=[]
for m in (3,7,35,39,15):
 pts=0
 for j,a in enumerate(adj):
  if m>>j&1:pts|=a
 groups,_,_,_=data(pts,m)
 gl=[g for g in groups if g[0]>=6]
 for rep in product(*gl):
  labs,ps,ns=pin(m,rep)
  full=5*m.bit_count()-2
  extra=full+1-pts.bit_count()-m.bit_count()
  stats.append((m,len(labs),len(ps),len(ns),extra))
  if extra>5 or len(ps)+len(ns)>64:continue
  ts=[sum(bool(row>>j&1)<<i for i,row in enumerate(ps+ns))for j in range(len(labs))]
  jt=(extra,len(ps),len(ns),len(labs)+extra-1,len(labs),sum(1<<(x-6)for x in rep),m,0,0,*ts)
  if jt not in jobs:jobs.append(jt)
print(Counter(stats))
Path('pins.jobs').write_text(''.join(' '.join(map(str,j))+'\n'for j in jobs))
