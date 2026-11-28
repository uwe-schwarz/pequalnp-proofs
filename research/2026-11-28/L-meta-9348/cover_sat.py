from pathlib import Path
import subprocess,sys,tempfile
d=Path(__file__).parent;seed=int(sys.argv[1]);secs=int(sys.argv[2]);limit=int(sys.argv[3]);size=int(sys.argv[4]);solver=sys.argv[5]
rect=[tuple(map(int,l.split()))for l in (d/'maximal.txt').read_text().splitlines()]
idx=[i for i,(a,b)in enumerate(rect)if a.bit_count()*b.bit_count()>=size]
if len(sys.argv)>6:
 import random
 random.Random(seed).shuffle(idx);eligible=set(idx[:int(sys.argv[6])]);idx=[i for i in idx if i in eligible or rect[i][0].bit_count()*rect[i][1].bit_count()==36]
N=len(idx);clauses=[];points=[[]for _ in range(441)]
for t,j in enumerate(idx,1):
 a,b=rect[j]
 for i in range(21):
  if a>>i&1:
   for v in range(21):
    if b>>v&1:points[i*21+v].append(t)
rows=[1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]
for t,poss in enumerate(points):
 if not rows[t//21]>>(t%21)&1:clauses.append(poss)
 else:assert not poss
V=N;previous=[]
for i in range(N):
 current=list(range(V+1,V+min(i+1,limit)+1));V+=len(current);v=i+1
 clauses.append([-v,current[0]])
 for j,p in enumerate(previous):
  clauses.append([-p,current[j]])
  clauses.append([-v,-p,current[j+1]] if j+1<len(current)else [-v,-p])
 previous=current
clauses.append([next(t for t,j in enumerate(idx,1)if rect[j][0].bit_count()*rect[j][1].bit_count()==36)])
with tempfile.NamedTemporaryFile('w')as f:
 print('p cnf',V,len(clauses),file=f)
 for c in clauses:print(*c,0,file=f)
 f.flush();r=subprocess.run([solver,'-q','-t',str(secs),'--seed='+str(seed),f.name],capture_output=True,text=True)
print('rects',N,'variables',V,'clauses',len(clauses),'status',r.returncode,flush=True)
if r.returncode==10:
 model={int(w)for line in r.stdout.splitlines()if line.startswith('v ')for w in line[2:].split()}
 out=[idx[t-1]for t in range(1,N+1)if t in model]
 assert len(out)<=limit
 for i in range(21):
  for j in range(21):
   assert any((rect[q][0]>>i)&(rect[q][1]>>j)&1 for q in out)==(not rows[i]>>j&1)
 print('FOUND',out,flush=True)
