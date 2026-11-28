from instance import *
from itertools import combinations
from collections import Counter
import sys
def data(points,lines,required=None,twin=True):
 required=required or [a for a in adj]
 groups={}
 for t in range(11):
  if not(points>>t&1):continue
  tag=(tuple(l for l in range(6)if lines>>l&1 and adj[l]>>t&1),tuple(l for l in range(6)if lines>>l&1 and required[l]>>t&1))
  if not twin:tag=(*tag,t)
  groups.setdefault(tag,[]).append(t+6)
 labs=[[j]for j in range(6)if lines>>j&1]+list(groups.values())
 gat=sum(len(g)-1 for g in labs)
 trans=lambda r:sum(bool(r&sum(1<<j for j in g))<<k for k,g in enumerate(labs))
 ps=sorted({trans((1<<j)|(1<<(6+t))) for j in range(6)if lines>>j&1 for t in range(11) if points>>t&1 and required[j]>>t&1})
 ns=maximal({trans(r)for r in neg})
 return labs,ps,ns,gat
if __name__=='__main__':
 s=[]
 for mask in range(1,64):
  lines=mask.bit_count()
  points=0
  for l,a in enumerate(adj):
   if mask>>l&1:points|=a
  labs,ps,ns,gat=data(points,mask)
  cap=5*lines-2
  ts=[sum(bool(r>>k&1)<<i for i,r in enumerate(ps+ns))for k in range(len(labs))]
  if len(ps)+len(ns)>64:continue
  s.append((cap-gat-len(labs)+1,len(ps),len(ns),cap-gat,len(labs),points,mask,0,0,*ts))
 s=[j for j in s if j[0]>=0];s.sort();Path('block.jobs').write_text(''.join(' '.join(map(str,j))+'\n'for j in s))
 print('all',Counter((j[0],j[6].bit_count())for j in s))
