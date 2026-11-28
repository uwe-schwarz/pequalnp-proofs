import re
from pathlib import Path
s=(Path(__file__).resolve().parent/'statement.txt').read_text()
arrays=[[int(v) for v in re.findall(r'\((\d+) : ℕ\)',a)] for a in re.findall(r'\[([^]]+)\]',s)]
pos,packed,adj=arrays[:3]
neg=[]
for z in range(153):
 b=packed[z//5]>>(11*(z%5))&2047
 neg.append(b<<6|sum((not(b&a))<<i for i,a in enumerate(adj)))
maximal=lambda x: sorted({m for m in x if all(m==n or m&~n for n in x)})
negmax=maximal(neg)
if __name__=='__main__':
 print('rows',len(pos),len(neg),len(negmax))
 for k in (1,2,3):
  import itertools
  allowed=[t for t in itertools.combinations(range(17),k) if all(sum(1<<j for j in t)&~m for m in negmax) and all(p&~sum(1<<j for j in t) for p in pos)]
  print('unconstrained minterms',k,len(allowed),allowed[:30])
