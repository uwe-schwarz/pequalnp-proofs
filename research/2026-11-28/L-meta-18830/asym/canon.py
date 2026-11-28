from itertools import permutations,product
from collections import defaultdict,Counter
from pathlib import Path
def task(cols):
 n=len(cols)
 l=[sum(1<<i for i,c in enumerate(cols)if c>>u&1)for u in range(8)]
 r=[sum(1<<i for i,c in enumerate(cols)if c>>(8+v)&1)for v in range(8)]
 neg={l[i]|r[i]for i in range(8)};pos={l[i]|r[j]for i in range(8)for j in range(8)if i!=j}
 neg=sorted(x for x in neg if not any(x!=y and x&y==x for y in neg))
 pos=sorted(x for x in pos if not any(x!=y and x&y==y for y in pos))
 return neg,pos
def canon(cols):
 neg,pos=task(cols);groups=defaultdict(list);n=len(cols)
 for i in range(n):
  key=tuple(sum(1 for x in side if x>>i&1 and x.bit_count()==s)for side in (neg,pos)for s in range(1,n+1))
  groups[key].append(i)
 best=None
 for p in product(*(permutations(groups[key])for key in sorted(groups))):
  by=sum(p,());mp=[1<<by.index(i)for i in range(n)];table=[0]*(1<<n)
  for m in range(1,1<<n):table[m]=table[m&(m-1)]|mp[(m&-m).bit_length()-1]
  value=(n,tuple(sorted(table[v]for v in neg)),tuple(sorted(table[v]for v in pos)))
  if best is None or value<best:best=value
 return best
if __name__=='__main__':
 p=Path(__file__).parent;unique={}
 for line in (p/'asymmetric-banks.txt').read_text().splitlines():
  i,k,n,*cols=map(int,line.split());key=canon(cols)
  if key not in unique or unique[key][0]<k:unique[key]=(k,line)
 print('canonical tail instances',len(unique),Counter(k for k,line in unique.values()))
 (p/'canonical-banks.txt').write_text('\n'.join(v for _,v in sorted(unique.values(),reverse=True))+'\n')
