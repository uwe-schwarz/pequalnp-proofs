from pathlib import Path
from functools import cache
from collections import Counter
import json
@cache
def splits(mask):
 a=(mask-1)&mask;sets=[]
 while a:
  b=(mask-1)&mask
  while b>a:
   if (a|b)==mask:sets.append((a,b))
   b=(b-1)&mask
  a=(a-1)&mask
 return tuple(sets)
def recover(cols,k):
 n=len(cols);masks=[sum(1<<j for j,c in enumerate(cols)if c>>i&1)for i in range(16)]
 assert all(masks)
 roots={1<<i for i in range(n)}
 req=frozenset(set(masks)-roots)
 @cache
 def seek(req,limit):
  if len(req)>limit:return
  avail=roots|req;best=None
  for m in req:
   options={frozenset((a,b))-avail for a,b in splits(m)}
   if frozenset() in options:continue
   options=[x for x in options if len(req)+len(x)<=limit]
   if not options:return
   if best is None or len(options)<len(best):best=options
  if best is None:return req
  for add in sorted(best,key=len):
   found=seek(req|add,limit)
   if found is not None:return found
 for cost in range(len(req),25-k+n-16+1):
  found=seek(req,cost)
  if found is None:continue
  avail=set(roots);requests={x:[]for x in roots|found};undo={}
  for m in sorted(found,key=int.bit_count):
   a,b=next((a,b)for a,b in splits(m)if a in avail and b in avail);avail.add(m);undo[m]=a,b
  for i,m in enumerate(masks):requests[m].append(i)
  gs=[];outputs={}
  for m in sorted(requests,key=int.bit_count,reverse=True):
   wires=requests[m];assert wires
   x=wires[0]
   for y in wires[1:]:gs.append((x,y,0));x=15+len(gs)
   if m in roots:outputs[m]=x
   else:
    a,b=undo[m];requests[a].append(x);requests[b].append(x)
  outs=[outputs[1<<j]for j in range(n)];ss=[1<<i for i in range(16)]
  for a,b,t in gs:ss.append(ss[a]|ss[b])
  assert [ss[j]for j in outs]==cols
  assert len(gs)==cost+16-n
  return gs,outs
 raise RuntimeError((cols,k,masks))
def main():
 from canon import canon
 d=Path(__file__).parent;rec={};profiles=Counter();tops={};orig={}
 for line in (d/'asymmetric-banks.txt').read_text().splitlines():
  i,k,n,*cols=map(int,line.split());gs,outs=recover(cols,k);new=25-len(gs);profiles[new-k]+=1
  key=canon(cols);orig[key]=max(k,orig.get(key,0))
  if key not in tops or tops[key][0]<new:
   tops[key]=(new,i,n,cols);rec[i]=[gs,outs]
 print('prefix savings distribution',profiles)
 more=[v for key,v in tops.items()if v[0]>orig[key]]
 print('canonical improved',len(more),Counter(v[0]for v in more))
 (d/'better-banks.txt').write_text(''.join(' '.join(map(str,[i,new,n,*cols]))+'\n' for new,i,n,cols in sorted(more,reverse=True)))
 (d/'exact-banks.txt').write_text(''.join(' '.join(map(str,[i,new,n,*cols]))+'\n' for new,i,n,cols in sorted(tops.values(),reverse=True)))
 (d/'exact-tapes.json').write_text(json.dumps({str(i):rec[i]for _,i,_,_ in tops.values()}))
if __name__=='__main__':main()
