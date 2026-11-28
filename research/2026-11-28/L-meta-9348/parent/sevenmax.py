from orbits import d,group,cells,Z,n
opts,full=group(3); opts.sort(key=lambda t:-t[1].bit_count())
best=0;pair=();N=len(opts)
for i,o in enumerate(opts):
 if 2*o[1].bit_count()<=best:break
 for j in range(i,N):
  a=opts[j]
  if o[1].bit_count()+a[1].bit_count()<=best:break
  k=(o[1]|a[1]).bit_count()
  if k>best:pair=(i,j);best=k
R=[r for i in pair for r in opts[i][2]];union=set.union(*(cells(*r)for r in R));assert len(union)==7*best
print('maximum coverage for two orbits',best,'of',full.bit_count(),'full board',len(union),'of',sum(r.bit_count()for r in Z))
(d/'orbit7-best.txt').write_text(''.join(f'{a} {b}\n'for a,b in R))
