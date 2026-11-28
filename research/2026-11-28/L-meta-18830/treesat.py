from pathlib import Path
from itertools import combinations
from functools import lru_cache
from subprocess import run
import sys,tempfile,random
d=Path(__file__).parent
@lru_cache(None)
def trees(n):
 if n==1:return ('x',)
 res=[]
 for k in range(1,n//2+1):
  for a in trees(k):
   for b in trees(n-k):
    if k==n-k and str(a)>str(b):continue
    res.append((a,b))
 return tuple(res)
def ref(t):
 tape=[];nxt=0
 def op(a,b,o):tape.append((a,b,o));return 7+len(tape)
 def tree(node,root=False):
  nonlocal nxt
  if node=='x':nxt+=1;return nxt-1,None
  a,x=tree(node[0]);b,y=tree(node[1]);v=op(a,b,1)
  for s in (x,y):
   if s is not None:v=op(v,s,0)
  return None if root else op(a,b,0),v
 tree(t,True);return tuple(tape)
def drop(gs,j,slot):
 z=gs[j][slot]
 def old(i):return z if i==j+8 else i-(i>j+8)
 return tuple((old(a),old(b),o) for i,(a,b,o) in enumerate(gs) if i!=j)
def shapes(K):
 pool={ref(t) for t in trees(8)}
 while len(next(iter(pool)))>K:pool={drop(g,j,b) for g in pool for j in range(len(g)-1) for b in [0,1]}
 found=set()
 for g in pool:
  g=tuple((min(a if a>=8 else -1,b if b>=8 else -1),max(a if a>=8 else -1,b if b>=8 else -1),o) for a,b,o in g)
  if g in found:continue
  seen={7+len(g)}
  for i in reversed(range(len(g))):
   if i+8 in seen:seen.update(g[i][:2])
  if not all(i+8 in seen for i in range(len(g))):continue
  found.add(g)
 return sorted(found)
def solve(g,solver,T,flex,id):
 # Project full gate truth onto all minimal positive and maximal negative rows.
 X=[1<<i for i in range(8)]+[(1<<i)|(1<<j) for i in range(8) for j in range(i)]
 C=[];v=0
 def var():
  nonlocal v
  v+=1;return v
 def choose(k):
  s=[var() for _ in range(k)];C.append(s)
  C.extend([-a,-b] for a,b in combinations(s,2));return s
 ref=[];leaf=[];ops=[];prior=None
 for idx,(a,b,t) in enumerate(g):
  ports=[];picks=[]
  for w in [a,b]:
   if w>=8:ports.append(ref[w-8]);picks.append(None);continue
   p=choose(8);picks.append(p)
   # First occurrence order removes the 8! input label symmetry.
   for j in range(1,8): C.append([-p[j]]+[s[j-1] for s in leaf])
   leaf.append(p);z=[var() for x in X];ports.append(z)
   for r,x in enumerate(X):
    for j,h in enumerate(p):C.append([-h,z[r] if x>>j&1 else -z[r]])
  if a==b==-1:
   for i,h in enumerate(picks[0]):
    for k in range(i+1):C.append([-h,-picks[1][k]])
  zz=[var() for _ in X];ref.append(zz);o=var();ops.append((o,picks))
  if not flex:C.append([o if t else -o])
  for x,y,z in zip(*ports,zz):
   C.extend([[-o,-x,-y,z],[-o,x,-z],[-o,y,-z],[o,x,y,-z],[o,-x,z],[o,-y,z]])
 for i,z in enumerate(ref[-1]):C.append([z if i>=8 else -z])
 for j in range(8):C.append([s[j] for s in leaf])
 with tempfile.NamedTemporaryFile('w') as f:
  print('p cnf',v,len(C),file=f)
  for c in C:print(*c,0,file=f)
  f.flush();p=run([solver,'-q','-t',str(T),f.name],capture_output=True,text=True)
 if p.returncode==10:
  yes={int(w) for y in p.stdout.splitlines() if y.startswith('v ') for w in y[2:].split()}
  tape=[]
  for (a,b,_),(o,ps) in zip(g,ops):
   a,b=[next(i for i,h in enumerate(s) if h in yes) if s else w for s,w in zip(ps,[a,b])]
   tape.append((a,b,int(o in yes)))
  for r in range(256):
   w=[bool(r>>i&1) for i in range(8)]
   for a,b,o in tape:w.append(w[a]&w[b] if o else w[a]|w[b])
   assert w[-1]==(r.bit_count()>=2)
  (d/f'threshold-{len(g)}.txt').write_text(''.join(f'{a} {b} {o}\n' for a,b,o in tape))
  print('WITNESS',len(g),id,tape,flush=True)
 if p.returncode not in (0,10,20):raise RuntimeError(p.stderr)
 return p.returncode
if __name__=='__main__':
 k,flex,i,count,secs=map(int,sys.argv[1:6]);solver=sys.argv[6];gs=shapes(k);random.Random(6).shuffle(gs);stats={}
 print('total',len(gs),'partition',i,count,flush=True)
 for j,g in enumerate(gs):
  if j%count!=i:continue
  r=solve(g,solver,secs,flex,j);stats[r]=stats.get(r,0)+1
  if r==10:break
  if (j//count)%25==0:print(j,stats,flush=True)
 print('done',stats,flush=True)
