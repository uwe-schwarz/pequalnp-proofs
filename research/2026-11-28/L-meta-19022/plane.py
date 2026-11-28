from itertools import combinations,product
D=(0,1,3,9)
centers=(0,12,10,4)
def pencil(l):return {((l+t)%13) for t in D}
def bits(v):return sum(1<<i for i in set(v))
neg=set()
for x in (7405575,23330829,5799955,22282261,21757977,19988517,19415081,6619269):
 for a,t,dual in product((1,3,9),range(13),(False,True)):
  p=bits(i for i in range(13) if x>>(13+(-(a*i+t)%13) if dual else (a*i+t)%13)&1)
  l=bits(i for i in range(13) if x>>((-(a*i+t)%13) if dual else 13+(a*i+t)%13)&1)
  neg.add(p|(l<<13))
def instance(lines):
 pp=set.union(*(pencil(l) for l in lines));ls=set(lines);active=bits(pp)|(bits(ls)<<13)
 pos=[1<<p|1<<(13+l) for l in sorted(ls) for p in sorted(pencil(l))]
 false={r&active for r in neg}
 maximal=[r for r in false if not any(r!=s and (r&s)==r for s in false)]
 wires=[(1<<i) for i in sorted(pp)]+[1<<(13+l) for l in sorted(ls)]
 for v in range(13):
  if v in centers:continue
  m=sorted(pencil(v)&pp)
  for size in (2,4):
   for sub in combinations(m,size):
    if bits(sub) not in wires:wires.append(bits(sub))
 return pos,maximal,wires
if __name__=='__main__':
 for n in (1,2,3,4):
  p,z,w=instance(centers[:n]);print(n,len(p),len(z),len(w),'sizes',[(k,sum(v.bit_count()==k for v in z)) for k in sorted({v.bit_count() for v in z})])
