from pathlib import Path
from itertools import combinations
import sys,subprocess,tempfile,json,os
def make(n,rows,ng,prefix,sort=True,read_all=True):
 clauses=[];nv=0
 def var():
  nonlocal nv;nv+=1;return nv
 def exactly(S):
  clauses.append(S)
  for a,b in combinations(S,2):clauses.append([-a,-b])
 def mux(f,out,val):
  if isinstance(val,bool):clauses.append([-f,out if val else -out])
  else:clauses.extend([[-f,-out,val],[-f,out,-val]])
 tab=[[bool(mask>>i&1) for mask,w in rows] for i in range(n)];steps=[];sels=[];reads=[[] for _ in range(n+ng)];previous=None
 for j in range(ng):
  W=n+j;L=[var() for _ in range(W)];R=[var() for _ in range(W)];exactly(L);exactly(R)
  for i in range(W):
   for k in range(i+1):clauses.append([-L[i],-R[k]])
   reads[i]+=[L[i],R[i]]
  op=var();y=[var() for _ in rows];a=[var() for _ in rows];b=[var() for _ in rows]
  for t in range(len(rows)):
   for i in range(W):mux(L[i],a[t],tab[i][t]);mux(R[i],b[t],tab[i][t])
   A,B,Y=a[t],b[t],y[t]
   clauses.extend([[op,-Y,A],[op,-Y,B],[op,-A,-B,Y],[-op,-A,Y],[-op,-B,Y],[-op,-Y,A,B]])
  if j<len(prefix):
   p,x,z=prefix[j];clauses.extend([[op if p else -op],[L[x]],[R[z]]])
  if sort and previous and j>len(prefix):
   # A proof can be sorted by the maximum parent index, then the smaller one.
   L0,R0=previous
   for i in range(len(R0)):
    for k in range(i):clauses.append([-R0[i],-R[k]])
    for l in range(i):
     for k in range(l):clauses.append([-R0[i],-R[i],-L0[l],-L[k]])
  previous=(L,R);steps.append((op,L,R));tab.append(y)
 for i in range(n+ng-1 if read_all else n):clauses.append(reads[i])
 for v,(_,w) in zip(tab[-1],rows):clauses.append([v if w else -v])
 return nv,clauses,steps
def synth(prefix,ng,seed,seconds,rows=None):
 if rows is None:
  rows=[((1<<i)|(1<<j),i//4!=j//4 and i%4!=j%4) for i in range(8) for j in range(i,8)]
 n,cs,st=make(8,rows,ng,prefix)
 with tempfile.TemporaryDirectory(prefix='pnp19222-') as d:
  f=Path(d)/'s.cnf'
  with f.open('w') as out:
   print('p cnf',n,len(cs),file=out)
   for c in cs:print(*c,0,file=out)
  try:r=subprocess.run([os.environ.get('SOLVER','cadical'),'-q','--seed='+str(seed),str(f)],capture_output=True,text=True,timeout=seconds)
  except subprocess.TimeoutExpired:return 'timeout'
  if r.returncode==20:return 'unsat'
  if r.returncode!=10:return r.stderr[-300:]
  m={int(v) for l in r.stdout.splitlines() if l.startswith('v ') for v in l[2:].split()}
  g=[(int(op in m),next(i for i,x in enumerate(L) if x in m),next(i for i,x in enumerate(R) if x in m)) for op,L,R in st]
  for inp,v in rows:
   wires=[bool(inp>>j&1) for j in range(8)]
   for k,i,j in g:wires.append((wires[i] or wires[j]) if k else (wires[i] and wires[j]))
   assert wires[-1]==v
  return g
if __name__=='__main__':
 seed=int(sys.argv[1]);prefixes=[[(1,0,1)],[(0,0,1)],[(1,0,4)],[(0,0,4)],[(1,0,5)],[(0,0,5)]]
 pp=prefixes[int(sys.argv[2])];ng=int(sys.argv[3]);secs=int(sys.argv[4]);r=synth(pp,ng,seed,secs)
 print('prefix',pp,'result',r,flush=True)
 if isinstance(r,list):Path(f'core-{ng}-{seed}.json').write_text(json.dumps(r))
