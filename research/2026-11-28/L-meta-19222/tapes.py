from pathlib import Path
D=Path(__file__).parent
def mkp():
    # Two bundles give the strict 4-by-4 crown on eight signals.
    cs=[];n=8
    def gate(o,a,b):
        cs.append((o,a,b));return n+len(cs)-1
    b01=gate(1,4,5);b23=gate(1,6,7)
    exc=[gate(1,5,b23),gate(1,4,b23),gate(1,b01,7),gate(1,b01,6)]
    ts=[gate(0,i,j) for i,j in enumerate(exc)]
    gate(1,gate(1,ts[0],ts[1]),gate(1,ts[2],ts[3]))
    return cs
def generate(k):
    if k==0:
        rows=[(1<<i|1<<j,int(i//4!=j//4 and i%4!=j%4)) for i in range(8) for j in range(i,8)]
        return 8,rows,mkp()
    n=8*k;gates=[]
    def g(o,a,b):gates.append((o,a,b));return 2*n+len(gates)-1
    outs=[]
    for i in range(k):
        base=8*i
        src=[g(1,base+j,n+base+4+j) for j in range(4)]+[g(1,n+base+j,base+4+j) for j in range(4)]
        if k==3:raise ValueError()
        for o,x,y in mkp():src.append(g(o,src[x],src[y]))
        outs.append(src[-1])
    if len(outs)>1:g(1,*outs)
    return 2*n,[(1<<i|1<<(n+j),int(i//4==j//4 and i%4!=j%4)) for i in range(n) for j in range(n)],gates
if __name__=='__main__':
 for k in range(3):
  n,rows,t=generate(k)
  for i,answer in rows:
   w=[(i>>j)&1 for j in range(n)]
   for o,a,b in t:w.append(w[a]|w[b] if o else w[a]&w[b])
   assert w[-1]==answer
  with (D/f'tape-{k}.txt').open('w') as f:
   print(n,len(rows),len(t),file=f)
   for x,y in rows:print(x,y,file=f)
   for o,a,b in t:print(o,a,b,file=f)
