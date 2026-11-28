from instance import adj,neg
from itertools import combinations
from pathlib import Path
import sys,subprocess,tempfile,random
m=int(sys.argv[1]);fuel=int(sys.argv[2]);seed=int(sys.argv[3]);solver=sys.argv[4];rounds=int(sys.argv[5]);rng=random.Random(seed)
out=[j for j in range(6)if m>>j&1];k=3*len(out) if len(sys.argv)>6 else 3*len(out)-1
inputs=[1<<j for j in range(11)]
for i,a in enumerate(adj):
 if m>>i&1:continue
 for s in range(1,2048):
  if s&~a==0 and s.bit_count()>1 and s not in inputs:inputs.append(s)
tests=[1<<j for j in range(11)]+[v>>6 for v in neg]
n=len(inputs)
class Sat:
 def __init__(self):self.cl=[];self.nv=0
 def v(self):self.nv+=1;return self.nv
 def add(self,*c):self.cl.append(c)
 def one(self,vs):
  self.add(*vs);last=0
  for x in vs:
   y=self.v();self.add(-x,y)
   if last:self.add(-last,y);self.add(-last,-x)
   last=y
def run(sel):
 s=Sat();left=[];right=[];vs=[];aa=[];bb=[];op=[];oo=[]
 for i in range(k):
  a=[s.v()for _ in range(n+i)];b=[s.v()for _ in range(n+i)];s.one(a);s.one(b);z=s.v()
  for l,v in enumerate(a):
   for w in b[:l+1]:s.add(-v,-w)
  if i:
   for l,v in enumerate(bb[-1]):
    if l>0:s.add(-v,*b[l:])
  aa.append(a);bb.append(b);op.append(z);yv=[];left.append([]);right.append([])
  for j,t in enumerate(sel):
   A,B,y=s.v(),s.v(),s.v();yv.append(y);left[-1].append(A);right[-1].append(B)
   for exact,h in [(a,A),(b,B)]:
    for t0,nonce in enumerate(exact):
     if t0<n:s.add(-nonce,h if inputs[t0]&tests[t] else -h)
     else:w=vs[t0-n][j];s.add(-nonce,-w,h);s.add(-nonce,w,-h)
   s.add(-z,A,-y);s.add(-z,B,-y);s.add(-z,-A,-B,y);s.add(z,-A,y);s.add(z,-B,y);s.add(z,A,B,-y)
  vs.append(yv)
 for h in out:
  v=[s.v()for i in range(k)];s.one(v);oo.append(v)
  for i,wire in enumerate(v):
   for j,t in enumerate(sel):
    p=tests[t]
    if t<11:s.add(-wire,vs[i][j]if adj[h]&p else -vs[i][j])
    elif not(adj[h]&p):s.add(-wire,-vs[i][j])
 def conj(lits):
  z=s.v()
  for h in lits:s.add(-z,h)
  s.add(z,*[-x for x in lits]);return z
 def disj(lits):return -conj([-h for h in lits])
 for ix,h in enumerate(out):
  anc={}
  for i in reversed(range(k)):
   ds=[oo[ix][i]]
   for j in range(i+1,k):ds.append(conj([anc[j],disj([aa[j][n+i],bb[j][n+i]])]))
   anc[i]=disj(ds)
  pts=[j for j in range(11)if adj[h]>>j&1]
  lhs={};rhs={}
  for i in range(k):
   for j in pts:
    lhs[i,j]=conj([left[i][j],-right[i][j]]);rhs[i,j]=conj([right[i][j],-left[i][j]])
  for length in [2,3,4]:
   for sub in combinations(pts,length):
    hits=[conj([anc[i],-op[i],disj([lhs[i,j]for j in sub]),disj([rhs[i,j]for j in sub])])for i in range(k)]
    for cl in combinations(hits,k-(length-1)+1):s.add(*cl)
    # The first branching node on paths for all chosen points sees all at once.
    s.add(*[conj([hits[i],*[vs[i][j]for j in sub]])for i in range(k)])
 # At least two AND gates and at least one active nested pair are necessary for an improvement.
 if len(sys.argv)<=6:
  for i,j in combinations(range(k),2):s.add(*[x for q,x in enumerate(op)if q not in(i,j)])
  for i in range(k):
   # A dominated OR can be replaced by its corresponding child. An AND with at most one true singleton can be dropped or replaced by that raw point.
   s.add(op[i],*[conj([left[i][j],-right[i][j]])for j in range(11)])
   s.add(op[i],*[conj([right[i][j],-left[i][j]])for j in range(11)])
   for j in range(11):s.add(-op[i],*[vs[i][t]for t in range(11)if t!=j])
 if len(sys.argv)<=6 and len(out)>=5:
  exceptional=[]
  for h in out:
   private=[conj([-vs[i][q]for q in range(11)if not(adj[h]>>q&1)])for i in range(k)]
   if len(out)==5:
    for a,b,c in combinations(private,3):s.add(-a,-b,-c)
   else:
    flag=s.v();exceptional.append(flag)
    for a,b,c in combinations(private,3):s.add(-a,-b,-c,flag)
  for a,b in combinations(exceptional,2):s.add(-a,-b)
 if len(sys.argv)>6:
  for i in range(k):s.add(*(row[i]for row in oo),*[row[n+i]for l in range(i+1,k)for row in [aa[l],bb[l]]])
 if len(sys.argv)>6 and sys.argv[6]=='fixed':
  low=[];final=[]
  for h in out:
   pts=[j for j in range(11)if adj[h]>>j&1];low.extend([(pts[0],pts[1]),(pts[2],pts[3])])
  low=sorted(low,key=lambda a:(a[1],a[0]))
  for h in out:
   pts=[j for j in range(11)if adj[h]>>j&1];kids=sorted([n+low.index((pts[0],pts[1])),n+low.index((pts[2],pts[3]))]);final.append(tuple(kids))
  top=sorted(final,key=lambda a:(a[1],a[0]))
  for i,(a,b)in enumerate(low+top):s.add(aa[i][a]);s.add(bb[i][b]);s.add(-op[i])
  for v,t in zip(oo,final):s.add(v[len(low)+top.index(t)])
 with tempfile.TemporaryDirectory(prefix='pnp18878-point-')as tmp:
  p=Path(tmp)/'data.cnf';p.write_text(f'p cnf {s.nv} {len(s.cl)}\n'+''.join(' '.join(map(str,c))+' 0\n'for c in s.cl))
  try:r=subprocess.run([solver,'-q',f'--seed={seed}',str(p)],timeout=fuel,capture_output=True,text=True)
  except subprocess.TimeoutExpired:return 'timeout',None
  if r.returncode==20:return 'unsat',None
  if r.returncode!=10:raise ValueError((r.returncode,r.stderr))
  model={int(t)for line in r.stdout.splitlines()if line.startswith('v ')for t in line.split()[1:]if int(t)>0}
 X=inputs.copy();g=[];wi=[]
 for i in range(k):
  a=next(j for j,v in enumerate(aa[i])if v in model);b=next(j for j,v in enumerate(bb[i])if v in model);op1=op[i]in model;g.append((a,b,int(op1)));X.append(X[a]&X[b]if op1 else X[a]|X[b])
 for row in oo:wi.append(n+next(i for i,x in enumerate(row)if x in model))
 errors=set()
 for j,t in enumerate(tests):
  v=[bool(z&t)for z in inputs]
  for a,b,z in g:v.append(v[a]and v[b]if z else v[a]or v[b])
  for l,y in zip(out,wi):
   if j<11 and v[y]!=bool(t&adj[l])or j>=11 and not(t&adj[l])and v[y]:errors.add(j)
 return 'sat',(list(errors),g,wi)
sel=list(range(11))
if seed%3==0:sel+=rng.sample(range(11,len(tests)),12)
for i in range(rounds):
 res,model=run(sel);print('mask',m,'round',i,'tests',len(sel),res,flush=True)
 if res!='sat':break
 ds,g,wi=model;print('violations',len(ds),flush=True)
 if not ds:
  Path(f'smallhit-{m}-{seed}.txt').write_text(repr((inputs,g,wi)));break
 sel.extend(rng.sample(ds,min(len(ds),5)))
