from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
import subprocess,sys,json
P=[];N=[]
for i,j in combinations(range(8),2):
 (P if i//4!=j//4 and i%4!=j%4 else N).append((1<<i)|(1<<j))
rows=P+N
raw=tuple(sum(((cell>>j)&1)<<i for i,cell in enumerate(rows)) for j in range(8))
p=(1<<len(P))-1; z=(1<<len(N))-1
def run(item):
 level,index,bank,gs=item
 vals=raw+tuple(bank)
 data=f'{len(P)} {len(N)} {12-level}\n'+''.join(f'{v&p} {z^(v>>len(P))} {i}\n' for i,v in enumerate(vals))
 r=subprocess.run(['./forms'],input=data,text=True,capture_output=True,check=True)
 if 'FOUND' in r.stdout:
  print('FOUND',level,index,gs,r.stdout,flush=True)
 if index%40==0:print('checked',level,index,flush=True)
 return 'FOUND' in r.stdout
if __name__=='__main__':
 stride,offset,workers=map(int,sys.argv[1:])
 for level in (1,2,3):
  items=[(level,i,*json.loads(line)) for i,line in enumerate(Path(f'helpers-{level}.jsonl').read_text().splitlines()) if i%stride==offset]
  with ThreadPoolExecutor(workers) as pool:
   wins=sum(pool.map(run,items))
  print('complete',level,'offset',offset,'cases',len(items),'solutions',wins,flush=True)
