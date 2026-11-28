from itertools import combinations
from collections import Counter
from pathlib import Path
from functools import lru_cache
import sys
ps=[0,1,2,3,5,6,7,8,9,11,12];ls=[0,2,5,6,11,12]
E=tuple(sum(1<<j for j,l in enumerate(ls)if (p-l)%13 in [0,1,3,9])for p in ps)
def cover(r):return min(m.bit_count()+sum(bool(x&~m)for x in r)for m in range(64))
@lru_cache(None)
def maxt(S):
 Q=len(S);n=max(k.bit_length()for k in S);return [(sum(1<<i for i,s in enumerate(S)if not(s&w)))|(w<<Q)for w in range(1<<n)if all(any((s>>j&1)and not(s&w)for s in S)for j in range(n)if not(w>>j&1))]
def cases(P,L,M,cap,helper):
 sql=[j for j in range(6)if L>>j&1]
 cols=lambda a:sum(1<<i for i,j in enumerate(sql)if a>>j&1)
 unique={}
 for i,p in enumerate(ps):
  if not(P>>i&1):continue
  key=(cols(E[i]&L),cols(M[i]), p if helper and p in(1,2) else -1)
  unique.setdefault(key,[]).append(p)
 groups=list(unique.values());truth=tuple(k[0]for k in unique);req=tuple(k[1]for k in unique)
 out=sum(len(g)-1 for g in groups);cost=cap-out;colsN=len(truth);raw=colsN+len(sql)
 pos=[(1<<i)|(1<<(j+colsN))for i,s in enumerate(req)for j in range(len(sql))if s>>j&1];neg=maxt(truth);rows=pos+neg
 if len(rows)>64:return
 atoms=[sum(1<<j for j,row in enumerate(rows)if row>>i&1)for i in range(raw)]
 if helper:
  h=next(i for i,g in enumerate(groups)if 1 in g);k=next(i for i,g in enumerate(groups)if 2 in g);atoms.append(atoms[h]|atoms[k])
 return len(pos),len(neg),cost,len(atoms),atoms
jobs=[];seen=set();los=0
for line in Path('subgraphs.txt').read_text().splitlines():
 n,fullCap,e,t,P,L=map(int,line.split())
 if n>int(sys.argv[1])or L.bit_count()<3:continue
 sub=[(b&L if P>>i&1 else 0)for i,b in enumerate(E)];pairs=[(i,j)for i,b in enumerate(sub)for j in range(6)if b>>j&1]
 for k in (1,2,3):
  if fullCap-k-n+1<0:continue
  for skip in combinations(pairs,k):
   m=sub.copy()
   for i,j in skip:m[i]^=1<<j
   if any((P>>i&1) and not b for i,b in enumerate(m))or any((L>>j&1) and not any(b>>j&1 for b in m)for j in range(6)):continue
   cap=e-k+4-cover([a^b for a,b in zip(E,m)]);sm=sum(1<<(6*i+j)for i,j in skip)
   for helper in ([0,1]if (P&6)==6 else [0]):
    extra=cap-n+1-helper
    if not 0<=extra<=int(sys.argv[2]):continue
    a=cases(P,L,m,cap,helper)
    if not a:continue
    pp,nn,co,sz,atoms=a;key=(pp,nn,tuple(sorted(atoms)),extra)
    if key in seen:continue
    seen.add(key);jobs.append((extra,pp,nn,co,sz,P,L,sm,helper,*atoms))
jobs.sort()
Path('partial-edges.jobs').write_text(''.join(' '.join(map(str,j))+'\n'for j in jobs))
print('case count',len(jobs),'surplus',Counter(j[0]for j in jobs))
