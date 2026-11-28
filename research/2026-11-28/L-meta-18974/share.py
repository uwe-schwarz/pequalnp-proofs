from block import *
import argparse
def search(lines,palette,seed):
 P,Z,ws,groups=project(lines,random.Random(seed),palette);rows=P+Z
 vals=[sum((1<<i) for i,x in enumerate(rows) if x&w) for w in ws]; negmark=(1<<len(rows))-(1<<len(P))
 def weak(v,u):return ((v^negmark)&~(u^negmark))==0
 seen={}
 for i,v in enumerate(vals):
  for j,w in enumerate(vals[:i]):
   for op,u in ((0,v&w),(1,v|w)):
    if not any(weak(u,r) for r in vals):seen.setdefault(u,(op,i,j))
 frontier=[(u,step) for u,step in seen.items() if not any(u!=v and weak(u,v) for v in seen)]
 random.Random(seed).shuffle(frontier)
 exe=W/'frontier';print('shared gates',len(frontier),flush=True)
 for idx,(v,extra) in enumerate(frontier):
  vs=vals+[v];cmd=f'{len(P)} {len(Z)} {len(vs)} {5*len(lines)-3}\n'+' '.join(map(str,vs))
  s=subprocess.run([str(exe)],input=cmd,text=True,capture_output=True,check=True)
  if idx%20==0:print('completed',idx,flush=True)
  if not s.stdout:continue
  steps={};gates=[extra]
  for l in s.stdout.splitlines():
   j,o,a,b=map(int,l.split())
   if not o:steps[j]=a;continue
   steps[j]=len(ws)+len(gates);gates.append((o-1,steps[a],steps[b]))
  def ev(x):
   w=[bool(x&t) for t in ws]
   for op,a,b in gates:w.append(w[a] or w[b] if op else w[a] and w[b])
   return w[-1]
  assert all(ev(x) for x in P) and not any(ev(x) for x in neg)
  print('valid gates',len(gates),flush=True);out=W/f'share-{seed}-{palette}.json'
  out.write_text(json.dumps([lines,groups,ws,gates]));return
 print('complete',len(frontier),flush=True)
if __name__=='__main__':search(tuple(map(int,sys.argv[1].split(','))),sys.argv[2],int(sys.argv[3]))
