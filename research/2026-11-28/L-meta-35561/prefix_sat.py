from pathlib import Path
import subprocess,tempfile,sys,json
import random
seed=int(sys.argv[1]); secs=int(sys.argv[2]); rng=random.Random(827374+seed)
edges=(9,17,18,33,34,48,65,72,80,96,129,130,132,136,144)
def target(x):return any(x&e==e for e in edges)
witnesses=json.loads(Path("mono-seeds.json").read_text())
full=witnesses[seed%len(witnesses)];available={i:i for i in range(8)};pre=[]
k=5+seed%3
for _ in range(k):
 choices=[(i,a,b,o) for i,(a,b,o) in enumerate(full,8) if i not in available and a in available and b in available]
 i,a,b,o=rng.choice(choices);pre.append((available[a],available[b],o));available[i]=7+len(pre)
h=rng.randrange(8+len(pre))
def features(x):
 v=[bool(x>>i&1) for i in range(8)]
 for a,b,o in pre:v.append(v[a] and v[b] if o else v[a] or v[b])
 v.append(not v[h])
 return v
masks=[sum(1<<i for i,b in enumerate(features(x)) if b) for x in range(256)]
pos=[x for x in range(256) if target(x) and not any(target(y) and x!=y and masks[x]&masks[y]==masks[y] for y in range(256))]
neg=[x for x in range(256) if not target(x) and not any(not target(y) and x!=y and masks[x]&masks[y]==masks[x] for y in range(256))]
rows=pos+neg
n=len(features(0));r=14-(n-8)
V=0;clauses=[];S=[];O=[];ref=[[features(x)[j] for x in rows] for j in range(n)]
def var():
 global V
 V+=1;return V
def choose(n):
 s=[var() for _ in range(n)];pref=[var() for _ in s];clauses.append(s)
 for i,k in enumerate(s):
  clauses.append([-k,pref[i]])
  if i:clauses.extend([[-pref[i-1],pref[i]],[-pref[i-1],-k],[-pref[i],pref[i-1],k]])
  else:clauses.append([-pref[i],k])
 return s,pref
for g in range(r):
 i=g+n;(a,pa),(b,pb)=choose(i),choose(i)
 for j in range(i):clauses.append([-b[j],pa[j-1]] if j else [-b[j]])
 if g:
  for j in range(i-1):clauses.append([-pb[j],prior[j]])
 prior=pb;S.append((a,b));o=var();O.append(o);out=[]
 for t in range(len(rows)):
  v=var();out.append(v);ports=[]
  for sel in (a,b):
   z=var();ports.append(z)
   for j,s in enumerate(sel):
    w=ref[j][t]
    if isinstance(w,bool):clauses.append([-s,z if w else -z])
    else:clauses.extend([[-s,-z,w],[-s,z,-w]])
  x,y=ports;clauses.extend([[-o,-x,v],[-o,-y,v],[-o,x,y,-v],[o,x,-v],[o,y,-v],[o,-x,-y,v]])
  if g+1==r:clauses.append([v if t<len(pos) else -v])
 ref.append(out)
for j in range(n,n+r-1):clauses.append([side[j] for i in range(j+1,n+r) for side in S[i-n]])
clauses.append([side[n-1] for pair in S for side in pair])
solver=next((Path.home()/'.elan/toolchains').glob('leanprover--lean4---v4.36.0/bin/cadical'))
with tempfile.NamedTemporaryFile('w') as f:
 print('p cnf',V,len(clauses),file=f)
 for c in clauses:print(*c,0,file=f)
 f.flush();p=subprocess.run([solver,'-q','-t',str(secs),'--seed='+str(seed),f.name],capture_output=True,text=True)
print('prefix',pre,'neg',h,'tail',r,'rows',len(rows),'seed',seed,'status',{0:'timeout',10:'SAT',20:'UNSAT'}[p.returncode],flush=True)
if p.returncode==10:
 model={int(q) for s in p.stdout.splitlines() if s.startswith('v ') for q in s[2:].split()}
 gs=[(int(O[i] in model),*[next(j for j,x in enumerate(side) if x in model) for side in pair]) for i,pair in enumerate(S)]
 for x in range(256):
  w=features(x)
  for op,a,b in gs:w.append((w[a] or w[b]) if op else (w[a] and w[b]))
  assert w[-1]==target(x)
 Path(f"flex-solved-{seed}.json").write_text(json.dumps([pre,h,gs]))
