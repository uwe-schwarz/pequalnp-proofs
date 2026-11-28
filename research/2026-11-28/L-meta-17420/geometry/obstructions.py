from itertools import combinations
from collections import Counter
from functools import lru_cache

edges=[(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),(4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
vset=[(1<<a)|(1<<b) for a,b in edges]
adj=[sum(1<<v for e in edges if u in e for v in e if u!=v) for u in range(11)]
def induced(x):return sum(1<<j for j,m in enumerate(vset) if x&m==m)
edge_set=[induced(x) for x in range(1<<11)]
ind=[x for x in range(1<<11) if not edge_set[x]]
max4=[x for x in ind if x.bit_count()==4]
print('independent sets by size',sorted(Counter(x.bit_count() for x in ind).items()))
iso=[]
def extend(p,m):
 if len(p)==11:
  iso.append(tuple(p));return
 u=len(p)
 for v in range(11):
  if m>>v&1 or adj[u].bit_count()!=adj[v].bit_count():continue
  if all((adj[u]>>w)&1==(adj[v]>>p[w])&1 for w in range(u)):
   extend(p+[v],m|(1<<v))
extend([],0)
def canon_v(x):return min(sum(1<<perm[i] for i in range(11) if x>>i&1) for perm in iso)
def canon_e(x):return min(sum(1<<edges.index(tuple(sorted((perm[a],perm[b])))) for i,(a,b) in enumerate(edges) if x>>i&1) for perm in iso)
print('automorphisms',len(iso),'maximum independent orbits',len({canon_v(x) for x in max4}))
for t in range(3):
 xs=[x for x in range(1<<11) if x.bit_count()==5+t and any(x&a==a for a in max4)]
 fam=sorted({edge_set[x] for x in xs},key=int.bit_count)
 minimal=[]
 for u in fam:
  if not any(u&v==v for v in minimal):minimal.append(u)
 reps=sorted({canon_e(u) for u in minimal})
 print('case',t,'subsets',len(xs),'vertex orbits',len({canon_v(x) for x in xs}),'induced edges',sorted(Counter(edge_set[x].bit_count() for x in xs).items()),'minimal edge masks',len(minimal),'edge orbits',len(reps),'orbit sizes by induced edge count',sorted(Counter(r.bit_count() for r in reps).items()))
 print('representatives',*[hex(i) for i in reps])
 print('min covers',sorted(Counter(min(11-x.bit_count() for x in range(1<<11) if edge_set[x]&~u==0) for u in minimal).items()))
