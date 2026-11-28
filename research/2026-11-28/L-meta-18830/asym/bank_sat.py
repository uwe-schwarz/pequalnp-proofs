from pathlib import Path
import sys,subprocess,tempfile,json
line=sys.argv[1];secs=int(sys.argv[2]);solver=sys.argv[3];delta=int(sys.argv[4])
seed,lim,n,*c=map(int,line.split());r=lim-delta
l=[sum(1<<i for i,q in enumerate(c)if q>>j&1)for j in range(8)]
rgt=[sum(1<<i for i,q in enumerate(c)if q>>(8+j)&1)for j in range(8)]
positive={l[i]|rgt[j]for i in range(8)for j in range(8)if i!=j};negative={l[i]|rgt[i]for i in range(8)}
pos=[v for v in positive if not any(x!=v and x&v==x for x in positive)]
neg=[v for v in negative if not any(x!=v and x&v==v for x in negative)]
rows=pos+neg
if r<min(m.bit_count() for m in range(1,1<<n) if all((p&~v&m)for p in pos for v in neg))-1:
 print('lower',seed,r);sys.exit()
def features(x):return [bool(x>>i&1) for i in range(n)]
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
with tempfile.NamedTemporaryFile('w') as f:
 print('p cnf',V,len(clauses),file=f)
 for c in clauses:print(*c,0,file=f)
 f.flush();p=subprocess.run([solver,'-q','-t',str(secs),'--seed='+str(seed),f.name],capture_output=True,text=True)
print('seed',seed,'tail',r,'rows',len(rows),{0:'timeout',10:'SAT',20:'UNSAT'}[p.returncode],flush=True)
if p.returncode==10:
 model={int(v)for q in p.stdout.splitlines()if q.startswith('v ')for v in q[2:].split()}
 gs=[]
 for i,pair in enumerate(S):
  a,b=(next(j for j,v in enumerate(side)if v in model)for side in pair);gs.append((a,b,0 if O[i] in model else 1))
 for a in range(8):
  for b in range(8):
   w=features(l[a]|rgt[b])
   for i,j,o in gs:w.append(w[i] and w[j]if o else w[i] or w[j])
   assert w[-1]==(a!=b)
 print('SOLUTION',seed,lim,c,gs,flush=True)
