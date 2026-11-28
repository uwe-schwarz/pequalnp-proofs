from pathlib import Path
import sys,tempfile,subprocess
d=Path(__file__).resolve().parent
from msynth import encode,evalfull
F=(4276676776<<32)|4004046976
f=lambda t:(F>>t)&1
rows=[(t,f(t)) for t in range(64) if all(f(t^(1<<i))!=f(t) for i in range(6) if (t>>i&1)==f(t))]
r=int(sys.argv[1]);part=int(sys.argv[2]);div=int(sys.argv[3]);lim=int(sys.argv[4]);solver=sys.argv[5]
nv,cl,m=encode(6,rows,r);seen=set();stats={}
def run(top):
 extra=[]
 for i,ab in enumerate(top,6):
  for k,slot in zip(ab,('S1','S2')):
   extra.append([m[slot][i,k]] if k>=6 else [m[slot][i,j] for j in range(6)])
 with tempfile.NamedTemporaryFile('w') as fp:
  print('p cnf',nv,len(cl)+len(extra),file=fp)
  for c in cl+extra:print(*c,0,file=fp)
  fp.flush()
  a=subprocess.run([solver,'-q','-t',str(lim),fp.name],text=True,capture_output=True)
 if a.returncode not in (0,10,20):raise RuntimeError((a.returncode,a.stderr))
 stats[a.returncode]=stats.get(a.returncode,0)+1
 if a.returncode==10:
  v={int(x) for l in a.stdout.splitlines() if l.startswith('v ') for x in l[2:].split()}
  g=[]
  for i in range(6,6+r):
   a,b=[next(j for j in range(i) if m[s][i,j] in v) for s in ('S1','S2')]
   g.append(('or' if m['isO'][i] in v else 'and',a,b))
  assert all(evalfull(6,g,t)==f(t) for t in range(64))
  print('witness',r,'source topology');print('\n'.join(f'{int(op=="or")} {a} {b}' for op,a,b in g),flush=True)
  return True
 return False
def inserted():
 for line in (d/'ordered.txt').open():
  fields=list(map(int,line.split()));dist,src,k=fields[:3]
  if k!=r-1 or dist>4:continue
  top=tuple(tuple(sorted((max(5,a),max(5,b)))) for a,b in zip(fields[4::3],fields[5::3]))
  for i,ab in enumerate(top):
   for t in range(2):
    for new in [5]+list(range(6,6+i)):
     wire=6+i
     parts=list(top[:i])+[tuple(sorted((ab[t],new)))]
     for j,old in enumerate(top[i:],i):
      ns=[v+int(v>=wire) for v in old]
      if j==i:ns[t]=wire
      parts.append(tuple(sorted(ns)))
     yield tuple(parts)
for top in inserted():
 if top in seen:continue
 seen.add(top)
 if (len(seen)-1)%div!=part:continue
 if run(top):break
 if sum(stats.values())%15==0:print(len(seen),stats,flush=True)
 if sum(stats.values())>=110:break
print('inserted shape totals',stats,flush=True)
