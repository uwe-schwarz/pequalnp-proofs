from itertools import combinations
from pathlib import Path
from functools import lru_cache
import sys
profile=int(sys.argv[1]);limit=int(sys.argv[2]);L=[0,2,5,6,11,12];D=[0,1,3,9];needed=[l for j,l in enumerate(L)if profile>>j&1];outer=[l for l in L if l not in needed];cost=5*len(needed)-2
ps=sorted({(r+d)%13 for r in needed for d in D});sig={p:{l for l in needed if (p-l)%13 in D}for p in ps}
pos=[(1<<p)|(1<<(13+l))for p in ps for l in sig[p]];neg=[]
for z in range(1<<len(needed)):
 req={l for j,l in enumerate(needed)if z>>j&1};absent={p for p in list(range(13))if all((p-l)%13 not in D for l in req)}
 if any(all((p-l)%13 not in D for p in absent)for l in set(needed)-req):continue
 neg.append(sum(1<<p for p in absent)+sum(1<<(13+l)for l in req))
a=[(1<<i,-1)for i in ps]+[(1<<(13+l),-1)for l in needed];a+=[(6,-2)]
for l in outer:
 support=[p for p in ps if (p-l)%13 in D]
 for k in range(2,len(support)+1):
  for g in combinations(support,k):a.append((sum(1<<p for p in g),l))
rows=pos+neg;tab=[sum(1<<i for i,w in enumerate(rows)if w&mask)for mask,l in a]
drop=set()
for i,(m,l)in enumerate(a):
 if l>=0 or l==-2:
  for j,(n,f)in enumerate(a):
   if i==j or f!=-1:continue
   p=(1<<len(pos))-1
   if (tab[i]&p)&~tab[j]==0 and (tab[j]&~p)&~tab[i]==0:drop.add(i);break
a=[x for j,x in enumerate(a)if j not in drop];tab=[x for j,x in enumerate(tab)if j not in drop]
r=len(a);allMask=(1<<r)-1
req={sum(1<<k for k,t in enumerate(tab)if (t>>i)&1 and not ((t>>(len(pos)+j))&1)) for i in range(len(pos))for j in range(len(neg))}
req=sorted(req,key=int.bit_count);req=[s for j,s in enumerate(req)if not any(q&~s==0 for q in req[:j])]
ban=[sum(1<<j for j,(b,h)in enumerate(a)if g==h and g>=0 and (b&m)and(b&~m)and(m&~b))for m,g in a]
res=set();stop=False;vis=set();
def rec(cur,allowed):
 global stop
 if stop or (cur,allowed)in vis:return
 vis.add((cur,allowed));n=cur.bit_count()
 valid=[q&allowed for q in req if not q&cur]
 if not valid:
  res.add(cur)
  if len(res)>=limit:stop=True;return
  if n<cost+1:
   for j in range(r):
    if allowed>>j&1:rec(cur|1<<j,allowed&~((2<<j)-1)&~ban[j])
  return
 if n>=cost+1:return
 valid.sort(key=int.bit_count)
 if not valid[0]:return
 # Disjoint uncovered requirements need distinct remaining library signals.
 chosen=0;lb=0
 for w in valid:
  if not(w&chosen):lb+=1;chosen|=w
 if n+lb>cost+1:return
 piv=valid[0]
 while piv:
  t=piv&-piv;piv^=t;k=t.bit_length()-1;allowed^=t;rec(cur|t,allowed&~ban[k])
rec(0,allMask)
from collections import Counter
print('profile',profile,'cost',cost,'library',r,'rows',len(pos),len(neg),'separation conditions',len(req),'bases',len(res),'sizes',sorted(Counter(w.bit_count()for w in res).items()),'complete',not stop,'nodes',len(vis))
out=Path(f'features-{profile}.txt')
with out.open('w')as f:
 print(len(pos),len(neg),cost,len(a),file=f)
 for ((m,g),t)in zip(a,tab):print(m,g,t,file=f)
 for w in sorted(res,key=lambda x:(-x.bit_count(),x)):print(w,file=f)
