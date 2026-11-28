from proof import *
import tempfile,subprocess,time,sys,random,os
ka='cadical'
class Encoder:
 def __init__(self):self.n=0;self.cs=[]
 def var(self):self.n+=1;return self.n
 def only(self,vs):
  self.cs.append(vs)
  if not vs:return
  if len(vs)<5:
   for i,j in combinations(vs,2):self.cs.append([-i,-j])
  else:
   old=None
   for v in vs[:-1]:
    q=self.var();self.cs.append([-v,q])
    if old:self.cs.extend([[-old,q],[-v,-old]])
    old=q
   self.cs.append([-vs[-1],-old])
 def either(self,vs):
  v=self.var();self.cs.append([-v]+vs);self.cs.extend([[-x,v] for x in vs]);return v
 def conj(self,a,b):
  v=self.var();self.cs.extend([[-a,-b,v],[a,-v],[b,-v]]);return v
 def eqor(self,x,vs):self.cs.append([-x]+vs);self.cs.extend([[-v,x] for v in vs])
def trywin(pf,S,extra,to,rng):
 n=len(pf.lines); N=len(S)-1
 # S was chosen convex in a topological sort, so its outside inputs never depend on S.
 avail=sorted({x for i in S for x in pf.steps[i-22][1:3] if x not in S})
 needed=sorted({x for i in range(22,n) if i not in S for x in pf.steps[i-22][1:3] if x in S}|({n-1}&S))
 if N<len(needed) or len(avail)<2 or not needed:return
 domain={t for i in avail+needed for t in pf.lines[i]}
 acts=set(t1 for t in domain for t1 in bits(t))
 for t in list(acts):
  for u in acts:
   if t>=u or neg(t)==u:continue
   i,j=t.bit_length()-1,u.bit_length()-1
   if i//2%3==j//2%3 and i%2==j%2 or extra and i//6==j//6 and i%2==j%2:
    if neg(t) in acts and neg(u) in acts:domain.add(t|u)
 ts=sorted(domain)
 rules=[]
 for t in ts:
  cm=bits(neg(t))
  if all(k in domain for k in cm) and (t.bit_count()==2 or t.bit_length()%2==0):
   rules.append(('cut',t,F(cm),0))
  if t.bit_count()==2:
   a,b=bits(t)
   if a in domain and b in domain:rules.append(('andIntro',a,F([b]),t))
 if not rules:return
 E=Encoder(); src=[]; rec=[]; outsel={i:[] for i in needed}; reads=[[] for k in range(N)]
 availcells=[[1 if t in pf.lines[i] else -1 for t in ts] for i in avail]
 one=E.var(); E.cs.append([one]); oldmax=[]; oldmin=[]
 for j in range(N):
  L,R,Y=[[E.var() for t in ts] for k in range(3)];sels=[]
  for port in (L,R):
   v=[E.var() for _ in range(len(avail)+j)];E.only(v);sels.append(v)
   for i,s in enumerate(v):
    if i<len(avail):
     for vv,sign in zip(port,availcells[i]):E.cs.append([-s,vv*sign])
    else:
     idx=i-len(avail);reads[idx].append(s)
     for vv,old in zip(port,src[idx]):E.cs.extend([[-s,-vv,old],[-s,vv,-old]])
  for a,b in zip(*sels):E.cs.append([-a,-b])
  # Order new proof lines by the latest premise, breaking ties by the earliest.
  # Every refutation admits this topological schedule.
  vecl,vecr=sels; H=[]; low=[]
  for k in range(len(vecl)):
   l=E.either(vecl[k:]);r=E.either(vecr[k:]);H.append(E.either([l,r]));low.append(E.conj(l,r))
  for k in range(1,len(oldmax)):E.cs.append([-oldmax[k],H[k]])
  eqhi=[]
  for k in range(len(oldmax)):
   eqhi.append(E.conj(oldmax[k],-H[k+1]))
  eq=E.either(eqhi)
  for k in range(1,len(oldmin)):E.cs.append([-eq,-oldmin[k],low[k]])
  oldmax=H;oldmin=low
  op=[E.var() for _ in rules];E.only(op)
  for k,t in enumerate(ts):
   l=E.either([v for v,(_,a,B,c) in zip(op,rules) if t==a])
   r=E.either([v for v,(_,a,B,c) in zip(op,rules) if t in B])
   add=E.either([v for v,(_,a,B,c) in zip(op,rules) if t==c])
   E.cs.extend([[-l,L[k]],[-r,R[k]]]);E.eqor(Y[k],[E.conj(L[k],-l),E.conj(R[k],-r),add])
  for i in needed:
   flag=E.var();outsel[i].append(flag);reads[j].append(flag)
   for t,y in zip(ts,Y):E.cs.append([-flag,y if t in pf.lines[i] else -y])
  src.append(Y);rec.append((sels,op))
 for outs in outsel.values():E.only(outs)
 for rr in reads:E.cs.append(rr)
 with tempfile.TemporaryDirectory(prefix='pcx189-window-') as tmp:
  fn=Path(tmp)/'q.cnf'
  with fn.open('w') as f:
   print('p cnf',E.n,len(E.cs),file=f);f.writelines(' '.join(map(str,x))+' 0\n' for x in E.cs)
  try:q=subprocess.run([ka,'-q','--seed='+str(rng.randrange(1,10000000)),str(fn)],capture_output=True,text=True,timeout=to)
  except subprocess.TimeoutExpired:return 'timeout'
  if q.returncode!=10:return 'unsat' if q.returncode==20 else 'unknown'
  model={int(w) for l in q.stdout.splitlines() if l.startswith('v ') for w in l[2:].split() if int(w)>0}
 local=[];ids=avail.copy()
 for j,((sl,sr),ops) in enumerate(rec):
  a=ids[next(i for i,e in enumerate(sl) if e in model)]; b=ids[next(i for i,e in enumerate(sr) if e in model)]
  m,t,us,_=next(op for v,op in zip(ops,rules) if v in model)
  step=(m,a,b,t) if m=='cut' else (m,a,b,t,next(iter(us)))
  ids.append(n+j);local.append(step)
 mapping={i:n+next(j for j,v in enumerate(vs) if v in model) for i,vs in outsel.items()}
 G={i:(m,mapping.get(a,a),mapping.get(b,b),*ts) for i,(m,a,b,*ts) in enumerate(pf.steps,22) if i not in S}
 G.update({n+j:s for j,s in enumerate(local)});np=Proof();cache={i:ax[i] for i in range(22)}
 def visit(i):
  if i in cache:return cache[i]
  m,a,b,*ts=G[i];c=(np.cut if m=='cut' else np.conj)(visit(a),visit(b),*ts);cache[i]=c;return c
 visit(mapping.get(n-1,n-1));assert np.lines[-1]==pf.lines[-1] and len(np.lines)<n
 return np
def randorder(pf,rng):
 todo=set(range(22,len(pf.lines)));avail=set(range(22));out=[]
 while todo:
  z=rng.choice([i for i in sorted(todo) if set(pf.steps[i-22][1:3])<=avail]);out.append(z);avail.add(z);todo.remove(z)
 return out
if __name__=='__main__':
 pf=replay(json.loads((W/'fast-51.json').read_text())); seed,budget,to=map(int,sys.argv[1:4]);rng=random.Random(seed);t0=time.monotonic();seen=set();stats={}
 while time.monotonic()-t0<budget:
  order=randorder(pf,rng);w=rng.choice([4,5,6,7,8,9,10,11,12]);i=rng.randrange(len(order)-w+1);S=F(order[i:i+w])
  if S in seen:continue
  seen.add(S);res=trywin(pf,S,rng.randrange(2),to,rng)
  if isinstance(res,Proof):res.write(f'window-{seed}-{len(res.lines)}.json');print('FOUND',S,len(res.lines),flush=True);break
  stats[str(res)]=stats.get(str(res),0)+1
  if len(seen)%25==0:print('attempts',len(seen),stats,flush=True)
