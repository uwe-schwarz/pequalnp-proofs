from plane import *
from itertools import combinations
import random,sys,subprocess,tempfile,json,time
K=lambda b:b.bit_count()
def project(lines,rng,palette):
 lines=tuple(lines);P=sorted(set.union(*(set(cell(l)) for l in lines)));raw=[1<<p for p in P]+[1<<(13+l) for l in lines]
 atoms=set(raw);groups={}
 for l in range(13):
  if l in lines:continue
  points=cell(l);rng.shuffle(points)
  a,b,c,d=points
  if palette=='relax':
   masks=[support(t) for k in (2,3,4) for t in combinations(points,k)]
  elif rng.randrange(2):masks=[support((a,b)),support((c,d)),support(points)]
  else:masks=[support((a,b)),support((a,b,c)),support(points)]
  groups[l]=masks;atoms.update(masks)
 removed=set()
 for l in lines:
  private=[p for p in cell(l) if sum(p in cell(l2) for l2 in lines)==1]
  removed.update(sorted(private)[1:])
 dead=support(removed)
 atoms={w&~dead for w in atoms if w&~dead}
 good=sorted((1<<p)|(1<<(13+l)) for l in lines for p in cell(l) if p not in removed)
 bad=sorted({x&~dead for x in neg})
 def sig(w,rows):return sum(1<<i for i,x in enumerate(rows) if x&w)
 pairs={w:(sig(w,good),sig(w,bad)) for w in sorted(atoms)}
 wires=[w for w in sorted(atoms) if pairs[w][0] and not any(w!=u and not(pairs[w][0]&~pairs[u][0]) and not(pairs[u][1]&~pairs[w][1]) and (pairs[w]!=pairs[u] or u<w) for u in pairs)]
 nvec={sig(z,wires):z for z in bad};nvec={s:z for s,z in nvec.items() if not any(s!=v and not(s&~v) for v in nvec)}
 return good,list(nvec.values()),wires,groups
def solve(lines,palette,seed,budget,timeout):
 rng=random.Random(seed);P,Z,W0,groups=project(lines,rng,palette);time0=time.monotonic();tot=0;N=5*len(lines)-2-sum(max(0,sum(sum(p in cell(l2) for l2 in lines)==1 for p in cell(l))-1) for l in lines)
 sample=rng.sample(Z,min(9,len(Z)));base=list(sample)
 while time.monotonic()-time0<budget:
  rows=P+sample;n=len(W0);cl=[];nv=0;S=[];O=[];used=[[] for _ in range(N)];values=[[bool(x&w) for x in rows] for w in W0]
  def var():
   nonlocal nv
   nv+=1;return nv
  def choice(m):
   sel=[var() for _ in range(m)];pref=[var() for _ in sel];cl.append(sel)
   for i,v in enumerate(sel):
    cl.append([-v,pref[i]])
    if i:cl.extend([[-pref[i-1],pref[i]],[-pref[i-1],-v],[-pref[i],pref[i-1],v]])
    else:cl.append([-pref[i],v])
   return sel,pref
  for k in range(N):
   L,lp=choice(n+k);R,rp=choice(n+k)
   for j in range(n+k):cl.append([-R[j],lp[j-1]] if j else [-R[0]])
   if k:
    for j in range(n+k-1):cl.append([-rp[j],prior[j]])
   prior=rp;op=var();O.append(op);S.append((L,R));out=[]
   for j in range(n,n+k):used[j-n].extend((L[j],R[j]))
   for i in range(len(rows)):
    w=var();out.append(w);ports=[]
    for sel in (L,R):
     v=var();ports.append(v)
     for j,f in enumerate(sel):
      x=values[j][i]
      if j<n:cl.append([-f,v if x else -v])
      else:cl.extend([[-f,-v,x],[-f,v,-x]])
    l,r=ports;cl.extend([[-op,-l,w],[-op,-r,w],[-op,l,r,-w],[op,l,-w],[op,r,-w],[op,-l,-r,w]])
    if k==N-1:cl.append([w if i<len(P) else -w])
   values.append(out)
  cl.extend(used[:-1])
  for i,mask in enumerate(W0):
   if mask.bit_count()==1:cl.append([v[i] for pair in S for v in pair])
  exe=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/cadical'
  with tempfile.TemporaryDirectory(prefix='pnp18974-block-') as td:
   fn=Path(td)/'s.cnf'
   with fn.open('w') as f:
    print('p cnf',nv,len(cl),file=f);f.writelines(' '.join(map(str,c))+' 0\n' for c in cl)
   res=subprocess.run([str(exe),'-q','--seed='+str(rng.randrange(1,99999)),'-t',str(timeout),str(fn)],capture_output=True,text=True)
  tot+=1
  print('query',tot,'lines',lines,'palette',palette,'wires',n,'negative rows',len(sample),'of',len(Z),'status',res.returncode,flush=True)
  if res.returncode==20:return
  if res.returncode!=10:
   if len(sample)>len(base) and rng.random()<.3:sample=base+rng.sample(sample[len(base):],max(0,len(sample)-len(base)-1))
   continue
  model={int(q) for x in res.stdout.splitlines() if x.startswith('v ') for q in x[2:].split() if int(q)>0}
  gates=[(int(o in model),*(next(j for j,v in enumerate(s) if v in model) for s in pair)) for o,pair in zip(O,S)]
  def ev(x):
   w=[bool(x&t) for t in W0]
   for op,a,b in gates:w.append(w[a] or w[b] if op else w[a] and w[b])
   return w[-1]
  assert all(ev(x) for x in P);wrong=[x for x in Z if ev(x)]
  if not wrong:
   (W/f'reduced-{seed}-candidate.json').write_text(json.dumps([lines,groups,W0,gates]));return
  sample+=rng.sample(wrong,min(4,len(wrong)))
if __name__=='__main__':solve(tuple(map(int,sys.argv[1].split(','))),sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]))
