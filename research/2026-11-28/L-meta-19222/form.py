from pathlib import Path
from itertools import combinations
D=Path(__file__).parent
P=[];N=[]
for i,j in combinations(range(8),2):
 (P if i//4!=j//4 and i%4!=j%4 else N).append((1<<i)|(1<<j))
def write(fn,gs,k):
 a=[(sum((v>>i&1)<<j for j,v in enumerate(P)),sum((1^(v>>i&1))<<j for j,v in enumerate(N))) for i in range(8)]
 for op,x,y in gs:
  p,q=a[x];r,s=a[y];a.append((p|r,q&s) if op else (p&r,q|s))
 with (D/fn).open('w') as o:
  print(len(P),len(N),k-len(gs),file=o)
  for i,(p,z) in enumerate(a):print(p,z,i,file=o)
if __name__=='__main__':
 pattern=[[],[(1,0,1)],[(1,0,4)],[(1,0,5)],[(0,0,5)],[(1,0,1),(1,2,3)],[(1,0,1),(1,4,5)],[(1,0,4),(1,1,5)],[(1,0,5),(1,1,4)],[(1,0,5),(1,1,6)]]
 for i,gs in enumerate(pattern):write(f'coreform-{i}.dat',gs,12)
