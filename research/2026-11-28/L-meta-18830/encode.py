from itertools import combinations,product
from functools import lru_cache
from pathlib import Path
from collections import Counter
d=Path(__file__).parent
def upper(n,cols):
 # Share arbitrary sub-ORs between coordinate indicators, keeping their actual gate tape.
 old={1<<i:i for i in range(n)};tape=[];parts=[set(1<<i for i in range(n) if c>>i&1) for c in cols]
 while any(len(v)>1 for v in parts):
  h=Counter(s for v in parts for s in combinations(sorted(v),2))
  a,b=max(h,key=lambda p:(h[p],int(p[0]|p[1] in old),p[0].bit_count()+p[1].bit_count()))
  c=a|b
  if c not in old:
   old[c]=n+len(tape);tape.append((old[a],old[b],0))
  for v in parts:
   if a in v and b in v:v.remove(a);v.remove(b);v.add(c)
 return tape,[old[next(iter(v))] if v else -1 for v in parts]
def covers(A,B,adj):return any((A>>i&1) and adj[i]&B for i in range(len(adj)))
def canonical(cols):
 # Relabel the eight indices using their masks. Dedup identical bank only; no assumption about output.
 return tuple(sorted(cols))
def walk():
 banks=set()
 for line in (d/'templates.txt').read_text().splitlines():
  n,g,*mis=map(int,line.split());adj=[0]*n
  for j in range(n):
   for i in range(j):
    if g>>(j*(j-1)//2+i)&1:adj[i]|=1<<j;adj[j]|=1<<i
  for S in combinations(mis,8):
   choices=[]
   for i,s in enumerate(S):
    L=[v for v in range(1,1<<n) if v&s==v and all(v&~t for j,t in enumerate(S) if i!=j)]
    choices.append(L)
   def put(sel):
    if len(sel)<8:
     for a in choices[len(sel)]:
      if all(covers(a,b,adj) for b in sel):yield from put((*sel,a))
     return
    cols=canonical([sum(((v>>j)&1)<<i for i,v in enumerate(sel)) for j in range(n)])
    cols=tuple(c for c in cols if c)
    if cols in banks:return
    banks.add(cols);tape,outs=upper(8,cols)
    # At most 17 gates after combining the two raw sides into eight indicators.
    # Test for an improvement on the original 19-gate upper bound as well.
    k=18-len(tape)
    if k<len(cols)-1:return
    yield cols,tape,outs,k
   yield from put(())
if __name__=='__main__':
 for i,(cols,tape,outs,k) in enumerate(walk()):
  print(i,k,len(cols),*cols,flush=True)
