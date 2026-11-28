from land import *
import tempfile,subprocess,random
from window import Encoder,ka
import time
def solve(tag,limit,seed,timeout,root,wd):
    P,G=pickle.loads((D/(tag+'.pickle')).read_bytes());ids={c:i for i,c in enumerate(P)};axi={ids[c] for c in ax};target=ids[F()];pp={ids[c] for c in ax[:4]};rng=random.Random(seed)
    crit=[]
    for a in range(4096):
        if (a.bit_count()==3 or a.bit_count()==4 and all((a>>(3*i)&7).bit_count()==1 for i in range(4))) and sum(not any((a&(e//2)).bit_count()%2==(e&1) for e in c) for c in ax)==1:crit.append(a)
    tt={e:sum(((a&(e//2)).bit_count()%2!=(e&1))<<i for i,a in enumerate(crit)) for c in P for e in c}
    M=[]
    for c in P:
        z=(1<<len(crit))-1
        for e in c:z&=tt[e]
        M.append(z)
    depth={i:0 for i in axi}
    for lev in range(1,17):
        news={z:lev for z,a,b,x in G if z not in depth and a in depth and b in depth}
        if not news:break
        depth.update(news)
    share={i for i,d in depth.items() if d<=wd and M[i].bit_count()<=12}|axi
    # First distinguish smaller or lower-depth conclusions. Ties include equivalent local parities.
    tie=[rng.random() for i in P]
    rank=lambda i:(depth[i],M[i].bit_count(),tie[i])
    edges={};ar={}
    rootvar=6 if root in [1,2] else 2*(1|(1<<3)) if root==3 else 2 if root==4 else 0
    for z,a,b,x in G:
        if a not in depth or b not in depth:continue
        if z==target and rootvar and not any(frozenset([rootvar+s]) in (P[a],P[b]) for s in (0,1)):continue
        if any(i not in share and M[i]&~M[z] for i in (a,b)):continue
        if not rank(a)<rank(z) or not rank(b)<rank(z):continue
        if x<0 and (M[a]!=M[z] and (a not in share or M[z].bit_count()<2)):continue
        edges.setdefault(z,[]).append((a,b,x))
    reach=axi.copy()
    for z in sorted(depth,key=rank):
        if any(a in reach and b in reach for a,b,x in edges.get(z,[])):reach.add(z)
    used={target};stack=[target]
    while stack:
        z=stack.pop()
        for a,b,x in edges.get(z,[]):
            if a not in reach or b not in reach:continue
            for i in (a,b):
                if i not in used:used.add(i);stack.append(i)
    if not axi<=used:return print('unreachable',len(used),len(axi-used),flush=True)
    E=Encoder();one=E.var();E.cs.append([one]);sel={i:(one if i in axi else E.var()) for i in used};E.cs.append([sel[target]])
    users=defaultdict(list);emap=[];marks=[]
    for z in used-axi:
        opts=[];weak=[]
        for a,b,x in edges[z]:
            if a not in reach or b not in reach:continue
            v=E.var();opts.append(v);emap.append((z,a,b,x,v));users[a].append((v,z));
            if a!=b:users[b].append((v,z))
            else:weak.append(v)
        if weak:marks.append(E.either(weak))
        E.only([-sel[z]]+opts)
    for a in used-{target}:
        opts=users[a];fs=[v for v,z in opts]
        if a not in share:E.only([-sel[a]]+fs);continue
        prev=[-one]*5
        for v in fs:
            E.cs.append([-v,-prev[-1]])
            prev=[E.either([y,E.conj(prev[k-1] if k else one,v)]) for k,y in enumerate(prev)]
        E.cs.extend([[-sel[a],prev[0]],[sel[a],-prev[0]]]); marks+=prev[1:]
        if a in axi:
            for k in range(len(crit)):
                if M[a]>>k&1:E.cs.append([v for v,z in opts if M[z]>>k&1])
    cnt=[one]+[-one]*(limit+1)
    for v in marks:
        cnt=[one]+[E.either([cnt[i],E.conj(cnt[i-1],v)]) for i in range(1,limit+2)]
    E.cs.append([-cnt[-1]])
    print('encoding',len(used),len(emap),len(marks),E.n,len(E.cs),flush=True)
    with tempfile.TemporaryDirectory(prefix='pcx119-forest-') as tmp:
        fi=Path(tmp)/'f.cnf'
        with fi.open('w') as f:
            print('p cnf',E.n,len(E.cs),file=f);f.writelines(' '.join(map(str,l))+' 0\n' for l in E.cs)
        try:r=subprocess.run([ka,'-q','--seed='+str(seed),str(fi)],capture_output=True,text=True,timeout=timeout)
        except subprocess.TimeoutExpired:return print('timeout',flush=True)
        if r.returncode!=10:return print('unsat' if r.returncode==20 else r.stderr,flush=True)
        mask={int(w) for l in r.stdout.splitlines() if l.startswith('v ') for w in l[2:].split() if int(w)>0}
        chosen={z:(a,b,x) for z,a,b,x,v in emap if v in mask};visited=set(axi);steps=[]
        def visit(z):
            if z in visited:return
            a,b,x=chosen[z];visit(a);visit(b);steps.append((z,a,b,x));visited.add(z)
        visit(target);print('sat',len(visited),flush=True);(D/f'forest-{tag}-{len(visited)}.pickle').write_bytes(pickle.dumps((P,steps)))
if __name__=='__main__':solve(sys.argv[1],*map(int,sys.argv[2:]))
