from orbits import rects,Z,rows,n,cells,d
from plane import orbit_maps
from collections import Counter
import sys
def masks(seq,mask):
 ans=0
 while mask:
  b=mask&-mask;ans|=1<<seq[b.bit_length()-1];mask-=b
 return ans
def expand(kind,rectangle):
 a,b=rectangle
 return {(masks(g,a),masks(h,b))for g,h in orbit_maps(kind)}
def generate(kind):
 group=orbit_maps(kind);board={(i,j)for i in range(n)for j in range(n)if Z[i]>>j&1}
 cc={(i,j):min((g[i],h[j])for g,h in group)for i,j in board}
 idx={p:i for i,p in enumerate(sorted(set(cc.values())))};mset={m for p in rects for m in p};options={}
 cache={q:{m:masks(q,m)for m in mset}for f in group for q in f}
 rem=set(rects)
 while rem:
  a,b=next(iter(rem));orb={(cache[g][a],cache[h][b])for g,h in group};assert orb<=rem;rem-=orb
  r=min(orb);cov=tuple(sorted({idx[cc[p]]for p in cells(*r)}));key=len(orb),cov
  if key not in options or r<options[key]:options[key]=r
 with (d/(kind+'.dat')).open('w')as f:
  print(len(idx),len(options),file=f)
  for (cost,cov),(a,b)in sorted(options.items()):print(cost,a,b,len(cov),*cov,file=f)
 print(kind,'order',len(group),'board',len(idx),'sizes',Counter(k for k,_ in options),flush=True)
if __name__=='__main__':
 for k in sys.argv[1:]:generate(k)
