from itertools import product,combinations
from orbits import rows
P=range(21)
def mul(x,y):
 a=x if y&1 else 0
 if y&2:a^=(x<<1)^(7 if x&2 else 0)
 return a
def normal(t):
 y=next(z for z in t if z);inv=next(i for i in range(1,4)if mul(i,y)==1)
 return tuple(mul(v,inv)for v in t)
pts=sorted({normal(t)for t in product(range(4),repeat=3)if any(t)})
def dot(p,q):return mul(p[0],q[0])^mul(p[1],q[1])^mul(p[2],q[2])
old=[{i for i in P if rows[i]>>j&1}for j in P]
new=[{i for i in P if not dot(pts[i],l)}for l in pts]
def tables(lines):
 join={tuple(sorted(pair)):j for j,l in enumerate(lines)for pair in combinations(l,2)}
 meet={(i,j):next(iter(lines[i]&lines[j]))for i,j in combinations(P,2)}
 return join,meet
jo,mo=tables(old);jn,mn=tables(new)
def fill(points):
 lines={}
 def put(k,v,m):
  if k in m:assert m[k]==v
  else:assert v not in m.values();m[k]=v
 while True:
  size=len(lines)+len(points)
  for i,j in combinations(sorted(points),2):put(jo[i,j],jn[tuple(sorted((points[i],points[j])))],lines)
  for i,j in combinations(sorted(lines),2):put(mo[i,j],mn[tuple(sorted((lines[i],lines[j])))],points)
  if size==len(lines)+len(points):return lines
frame=next(f for f in combinations(P,4) if all(len({jo[tuple(q)]for q in combinations(g,2)})==3 for g in combinations(f,3)))
M=dict(zip(frame,[pts.index(q)for q in [(1,0,0),(0,1,0),(0,0,1),(1,1,1)]]))
L=fill(M)
f,g=next((i,j)for i in sorted(set.union(*(old[l]for l in L))-set(M)) for j in sorted(set.union(*(new[l]for l in L.values()))-set(M.values()))if all((i in old[l])==(j in new[v])for l,v in L.items()))
M[f]=g;L=fill(M)
assert len(M)==len(L)==21 and all((i in old[j])==(M[i] in new[L[j]])for i in P for j in P)
def perms(f):
 r={i:next(q for q in P if pts[M[q]]==normal(f(*pts[M[i]])))for i in P}
 c={j:next(b for b in P if {r[i]for i in old[j]}==old[b])for j in P}
 return r,c
E,F=perms(lambda x,y,z:(x^y,y,z))
H,I=perms(lambda x,y,z:(x^mul(2,y),y,z))
K,V=perms(lambda x,y,z:(x^y,y^z,z))
G,J=perms(lambda x,y,z:(y,z,x))
def sherm(i,j):return {v:k for k,v in M.items()}[L[j]],{v:k for k,v in L.items()}[M[i]]
def herm(i,j):
 a,b=sherm(i,j);r,c=FROB
 return r[a],c[b]
FROB=perms(lambda x,y,z:(mul(x,x),mul(y,y),mul(z,z)))
HD=perms(lambda x,y,z:(mul(2,x),y,z))
FIVE=perms(lambda x,y,z:(y,x^mul(2,y),z))
SWAP=perms(lambda x,y,z:(y,x,z))
ZEL=perms(lambda x,y,z:(x^z,y,z))
ZEL2=perms(lambda x,y,z:(x,y^z,z))
def orbit_maps(kind):
 base=tuple(range(21))
 gen={'homology':[HD], 'order5':[FIVE], 'kleinaxis':[(E,F),(H,I)], 'kleincenter':[(E,F),ZEL], 'klein2':[(E,F),ZEL2], 'permutations':[(G,J),SWAP]}[kind]
 cur=[(base,base)];seen=set(cur)
 for r,c in cur:
  for a,b in gen:
   nxt=(tuple(a[i]for i in r),tuple(b[j]for j in c))
   if nxt not in seen:seen.add(nxt);cur.append(nxt)
 return cur
