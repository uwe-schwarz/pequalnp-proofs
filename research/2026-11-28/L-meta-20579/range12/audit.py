from pathlib import Path
from collections import Counter
import itertools,re,sys
d=Path(__file__).resolve().parent
unit=(d.parent/'statement.txt').read_text()
rows=[int(x,16) for x in re.findall(r'0x[0-9a-fA-F]+',unit)]
assert len(rows)==32
path=Path(sys.argv[1])
g=[list(map(int,l.split())) for l in path.read_text().splitlines()]
not_idx,=[j for j,(t,a,b) in enumerate(g) if t==2]
counts=Counter()
bits=0
for r,c in itertools.product(range(32),repeat=2):
 v=[i==r for i in range(32)]+[j==c for j in range(32)]
 for t,a,b in g:
  assert t in (0,1,2) and 0<=a<len(v) and 0<=b<len(v)
  v.append(v[a] and v[b] if t==0 else v[a] or v[b] if t==1 else not v[a])
 assert v[-1]==bool((rows[r]>>c)&1)
 if r==0 and c<6 and v[64+not_idx]:bits|=1<<c
 counts[v[-1]]+=1
assert bits==12
print('gates',len(g),'signature',format(bits,'02x'),'NOT index',not_idx,'valid promised cases',sum(counts.values()),'true',counts[True])
