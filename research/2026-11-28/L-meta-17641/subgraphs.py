from itertools import permutations
from collections import Counter
from pathlib import Path
lines=[0,2,5,6,11,12];ps=[0,1,2,3,5,6,7,8,9,11,12];D=[0,1,3,9]
E=[sum(1<<j for j,l in enumerate(lines)if (p-l)%13 in D)for p in ps]
from functools import lru_cache
@lru_cache(None)
def analyze(P,L):
 sub=[(a&L if P>>i&1 else 0)for i,a in enumerate(E)]
 e=sum(x.bit_count()for x in sub);r=[a^b for a,b in zip(E,sub)]
 t=min(m.bit_count()+sum(bool(a&~m)for a in r)for m in range(64))
 cost=e+4-t;n=sum(bool(a)for a in sub)+len({j for a in sub for j in range(6)if a>>j&1})
 if n-1>cost:return None
 return n,cost,e,t
A=[0,2,4];B=[1,3,5];sym=[]
for lp in permutations(A):
 for rp in permutations(B):
  for sw in range(2):
   perm=[0]*6
   for i in range(3):perm[A[i]]=lp[i]^(sw);perm[B[i]]=rp[i]^(sw)
   def tr(m):return sum(1<<perm[j]for j in range(6)if m>>j&1)
   pts=[E.index(tr(m))for m in E]
   sym.append(([sum(1<<pts[j]for j in range(11)if m>>j&1)for m in range(2048)], [tr(m)for m in range(64)]))
seen=set();best=[]
for P in range(1,2048):
 for L in range(1,64):
  if (P,L)in seen:continue
  seen.update((p[P],l[L])for p,l in sym)
  if any((P>>j&1)and not(a&L)for j,a in enumerate(E))or any((L>>i&1)and not any((P>>j&1)and(a>>i&1)for j,a in enumerate(E))for i in range(6)):continue
  a=analyze(P,L)
  if a:best.append((*a,P,L))
best.sort();print(Counter(a[0]for a in best));print(*best[:50],sep='\n')
Path('subgraphs.txt').write_text(''.join(' '.join(map(str,t))+'\n'for t in best))
