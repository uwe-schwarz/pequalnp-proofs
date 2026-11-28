"""Enumerate helper truth-table banks modulo automorphisms of the eight-vertex cube."""
from itertools import combinations, permutations
from pathlib import Path
import json,sys
from form import P,N
rows=P+N
raw=tuple(sum(((cell>>j)&1)<<i for i,cell in enumerate(rows)) for j in range(8))
positive=(1<<len(P))-1
negative=(1<<len(rows))-1-positive
perms=[]
for p in permutations(range(4)):
 for swap in (0,1):
  z=(*p,*(4+x for x in p)) if not swap else (*(4+x for x in p),*p)
  ids=[rows.index(sum(1<<z[j] for j in range(8) if cell>>j&1)) for cell in rows]
  perms.append(ids)
cache={}
def orbit(x):
 if x not in cache:
  ids=[i for i in range(len(rows)) if x>>i&1]
  cache[x]=tuple(sum(1<<p[i] for i in ids) for p in perms)
 return cache[x]
def canon(bank):
 return min(tuple(sorted(arr)) for arr in zip(*(orbit(v) for v in bank)))
def dominates(a,b):
 return bool(not ((b&~a&positive)|(a&~b&negative)))
banks=[((),())]
for level in range(1,int(sys.argv[1])+1 if len(sys.argv)>1 else 4):
 nxt={}
 for bank,gs in banks:
  available=raw+bank
  for a,b in combinations(range(len(available)),2):
   x,y=available[a],available[b]
   for op,v in ((0,x&y),(1,x|y)):
    if not v&positive or v&negative==negative or any(dominates(q,v) for q in available):
     continue
    new=bank+(v,); key=canon(new)
    if key not in nxt:nxt[key]=(new,gs+((op,a,b),))
 banks=list(nxt.values());print(level,len(banks),flush=True)
 with Path(f'helpers-{level}.jsonl').open('w') as f:
  for bank,gs in banks:print(json.dumps([bank,gs]),file=f)
