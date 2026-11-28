from ortools.sat.python import cp_model
from pathlib import Path
import sys
seed=int(sys.argv[1]);kind=sys.argv[2];secs=int(sys.argv[3]);start=Path(sys.argv[4])
R=[tuple(map(int,l.split()))for l in Path('maximal.txt').read_text().splitlines()]
v=list(map(int,start.read_text().split()))
rs=([R[i]for i in v]if len(v)==14 else list(zip(v[::2],v[1::2])))
rows=[1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]
M=cp_model.CpModel();pool=list(range(21));Z=[(i,j)for i in pool for j in pool if not(rows[i]>>j&1)]
if kind in ('factor','max','shapes'):
 base=max(rs,key=lambda p:p[0].bit_count()*p[1].bit_count());rs.remove(base);rs=[base,*sorted(rs)]
 A=[[M.new_bool_var(f'a{i}_{c}')for c in range(14)]for i in pool];B=[[M.new_bool_var(f'b{j}_{c}')for c in range(14)]for j in pool]
 for i in pool:
  for c,(a,b)in enumerate(rs):M.add_hint(A[i][c],int(a>>i&1));M.add_hint(B[i][c],int(b>>i&1))
  M.add(A[i][0]==(rs[0][0]>>i&1));M.add(B[i][0]==(rs[0][1]>>i&1))
 if kind in ('max','shapes'):
  for c in range(14):
   for i in pool:M.add_bool_or([A[i][c]]+[B[j][c] for j in pool if rows[i]>>j&1])
   for j in pool:M.add_bool_or([B[j][c]]+[A[i][c] for i in pool if rows[i]>>j&1])
   if kind=='shapes':
    ra=M.new_int_var(1,16,'');cb=M.new_int_var(1,16,'');M.add(ra==sum(A[i][c]for i in pool));M.add(cb==sum(B[i][c]for i in pool))
    M.add_allowed_assignments([ra,cb],sorted({(a.bit_count(),b.bit_count())for a,b in R if a.bit_count()*b.bit_count()>=24}))
  if kind=='shapes':
   for i in pool:
    M.add(sum(A[i])>=3);M.add(sum(A[i])<=6);M.add(sum(B[i])>=3);M.add(sum(B[i])<=6)
 for c in range(1,13):M.add(sum((1<<i)*A[i][c]for i in pool)<=sum((1<<i)*A[i][c+1]for i in pool))
 for i in pool:
  for j in pool:
   if rows[i]>>j&1:
    for c in range(14):M.add_bool_or([A[i][c].Not(),B[j][c].Not()])
 bad=[]
 for i,j in Z:
  m=M.new_bool_var('');bad.append(m);vals=[];hit=False
  for c,(a,b)in enumerate(rs):
   h=bool(a>>i&b>>j&1);t=M.new_bool_var('');M.add_implication(t,A[i][c]);M.add_implication(t,B[j][c]);M.add_hint(t,int(h));hit|=h;vals.append(t)
  M.add_bool_or([*vals,m]);M.add_hint(m,int(not hit))
 def extract(s):return [(sum(1<<i for i in pool if s.value(A[i][c])),sum(1<<i for i in pool if s.value(B[i][c])))for c in range(14)]
else:
 import random
 rng=random.Random(seed);S=set(R.index(v)for v in rs)
 for f in Path('.').glob('best-14-*.txt'):
  S.update(map(int,f.read_text().split()))
 S.update(i for i,(a,b)in enumerate(R)if a.bit_count()*b.bit_count()==36)
 if kind=='cover':S=set(range(len(R)))
 elif kind=='cut':S.update(rng.sample(range(len(R)),1600))
 S=sorted(S);var={i:M.new_bool_var(str(i))for i in S}
 for i in S:M.add_hint(var[i],int(R[i]in rs))
 M.add(sum(var.values())<=14)
 bad=[]
 for i,j in Z:
  miss=M.new_bool_var('');bad.append(miss);M.add_bool_or([miss]+[var[q]for q in S if R[q][0]>>i&R[q][1]>>j&1]);M.add_hint(miss,int(not any(a>>i&b>>j&1 for a,b in rs)))
 def extract(s):return [R[i]for i in S if s.value(var[i])]
M.minimize(sum(bad));M.add(sum(bad)<=2)
class Progress(cp_model.CpSolverSolutionCallback):
 def on_solution_callback(self):
  found=extract(self);miss=sum(not any(a>>i&b>>j&1 for a,b in found)for i,j in Z)
  print('incumbent',miss,flush=True)
  if miss<=1:
   name=f'verified14-cp-{seed}.txt'if not miss else f'one-cp-{seed}.txt'
   Path(name).write_text(''.join(f'{a} {b}\n'for a,b in found));assert len(found)<=14
   assert all(all(not(a>>i&b>>j&1)for i in pool for j in pool if rows[i]>>j&1)for a,b in found)
   if not miss:self.stop_search()
s=cp_model.CpSolver();s.parameters.max_time_in_seconds=secs;s.parameters.random_seed=seed;s.parameters.num_workers=2
s.parameters.use_optimization_hints=True
st=s.solve(M,Progress());print('status',s.status_name(st),'bound',s.best_objective_bound,flush=True)
