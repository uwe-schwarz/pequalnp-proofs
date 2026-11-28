from core import synth
from pathlib import Path
import sys,json
front = [
 [(1,0,1),(1,2,3)],[(1,0,1),(1,4,5)],[(1,0,1),(1,4,6)],
 [(1,0,4),(1,1,5)],[(1,0,5),(1,1,4)],[(1,0,1),(1,2,8)],
 [(1,0,1),(0,2,8)],[(0,0,5),(1,1,6)],
 [(1,0,1),(1,2,3),(1,1,9)],[(1,0,1),(1,2,3),(1,4,5)],
 [(1,0,1),(1,4,5),(0,8,9)],[(1,0,1),(1,6,7),(0,8,9)]]
k=int(sys.argv[1]);res=synth(front[k],12,164+k,80)
print(k,front[k],res,flush=True)
if isinstance(res,list):Path(f'core-win-{k}.json').write_text(json.dumps(res))
