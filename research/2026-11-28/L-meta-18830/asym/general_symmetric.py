from itertools import permutations,product
from pathlib import Path
from collections import Counter,defaultdict
import sys,json
from exact_prefix import recover
from canon import canon
n=int(sys.argv[1]);d=Path(__file__).parent
items=list(range(1,(1<<n)-1));allvars=(1<<n)-1
W={};counts=Counter();tapes={}
def ideals(chosen,rest):
 if len(chosen)==8:
  consume(chosen);return
 for j in range(len(rest)-7+len(chosen)):
  m=rest[j]
  ideals(chosen+(m,),[x for x in rest[j+1:]if x&m!=m and x&m!=x])
tables=[]
for p in permutations(range(n)):
 table=[0]*(1<<n)
 for i in range(1,1<<n):table[i]=table[i&(i-1)]|1<<p[(i&-i).bit_length()-1]
 tables.append(table)
seen=set()
def consume(D):
 counts['all']+=1
 if D in seen:return
 for t in tables:seen.add(tuple(sorted(t[x]for x in D)))
 counts['isom']+=1
 options=[]
 for i,raw in enumerate(D):
  private=[a for a in range(1,1<<n)if a&raw==a and all(a&v!=a for j,v in enumerate(D)if i!=j)]
  options.append([(a,b)for a in private for b in private if a|b==raw])
 for pairs in product(*options):
  if not all(a==b for a,b in pairs):continue
  counts['asym']+=1
  types=set(v for pair in pairs for v in pair);rep=sorted(m for m in types if m.bit_count()>1)
  # A valid cone of at most 25 gates must leave enough for a nonconstant tail.
  if len(rep)+16-n>25:continue
  cols=[sum(1<<(i+8*side) for i,row in enumerate(pairs)for side,v in enumerate(row)if v>>j&1)for j in range(n)]
  if 0 in cols:continue
  k=canon(cols)
  gs,out=recover(cols,-12)
  if k in W and len(gs)>=W[k][0]:continue
  if len(gs)>24:continue
  W[k]=(len(gs),cols,gs,out)
ideals((),items)
print(n,counts,'canonical',len(W),'prefix costs',Counter(v[0]for v in W.values()),flush=True)
with(d/f'general-symmetric-{n}.txt').open('w')as out:
 for i,(s,cols,gs,wires)in enumerate(W.values()):
  print(i,25-s,n,*cols,file=out);tapes[i]=[gs,wires]
(d/f'general-symmetric-{n}-tapes.json').write_text(json.dumps(tapes))
