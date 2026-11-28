from pathlib import Path
from itertools import combinations,permutations,product
from collections import defaultdict
import re,sys,pickle,os,time
D=Path(__file__).resolve().parent
RES2=D.parent/'L-pcx-189'
sys.path.insert(0,str(RES2))
import proof as res2
F=frozenset
pairing=((0,1),(2,3))
ax=[F(2*(1<<(3*i+j))+1 for j in range(3)) for i in range(4)]+[F([2*(1<<(3*i+h)),2*(1<<(3*j+h))]) for h in range(3) for i,j in combinations(range(4),2)]
root=F()
def natives(c):return F((2*(1<<(i%12)))+int(i<12) for i in range(24) if c>>i&1)
def relabel(c,pp,hh):
    def tr(eq):
        f,b=divmod(eq,2)
        return 2*sum(1<<(3*pp[v//3]+hh[v%3]) for v in range(12) if f>>v&1)+b
    return F(map(tr,c))
def orbit(C):
    return {relabel(c,pp,hh) for c in C for hh in permutations(range(3)) for pp in permutations(range(4)) if {pp[0],pp[1]} in [{0,1},{2,3}]}
def seeded():
    s=(D.parents[2]/'lean/PEqualNP/Outside/L_pcx_123.lean').read_text();lines=[]
    for k in range(58):
        line=re.search(rf'^def l{k} : LinClause VV := (.*)$',s,re.M)[1]
        lines.append(F(2*(1<<(3*int(i)+int(h)))+(b=='true') for i,h,b in re.findall(r'\(\(\{\((\d), (\d)\)\} : Finset VV\), (true|false)\)',line)))
    assert lines[:22]==ax and not lines[-1]
    return lines
def variants(C):
    # Fix a two-pigeon pair in each column. On its four truth assignments, chart all
    # singleton, two-axis and parity encodings of a native disjunction or a Res(2) term.
    # The one-equation candidates are allowed even when replacing a non-linear subset.
    out=[]
    for ab in pairing:
        for h in range(3):
            ii,jj=(3*i+h for i in ab);a,b=1<<ii,1<<jj
            basis=[2*a,2*a+1,2*b,2*b+1,2*(a^b),2*(a^b)+1]
            terms=[t for t in C if {i//2 for i in range(24) if t>>i&1}<={ii,jj}]
            if not terms:continue
            ids={ii:0,jj:1}
            def value(t,x):return all((x>>ids[i//2]&1)==(i%2) for i in range(24) if t>>i&1)
            def trueq(q,x):return (((x&1) if (q//2&a) else 0)^((x>>1) if (q//2&b) else 0))==(q&1)
            patt=sum((any(value(t,x) for t in terms))<<x for x in range(4))
            table=[]
            for n in [1,2]:
                for qs in combinations(basis,n):
                    pat=sum(any(trueq(q,x) for q in qs)<<x for x in range(4))
                    if pat==15:continue
                    # Either equivalent basis or a best one-equation
                    # approximation of the singleton truth table or its complement.
                    if pat==patt or n==1 and (patt&~pat==0 or pat&~patt==0) or os.environ.get('BROAD') and patt.bit_count()==1 and patt&~pat==0:
                        table.append(qs)
            out.append(table)
    return {F(v for tup in selection for v in tup) for selection in product(*out)}
def std_to_res2(c):
    return F(1<<(2*((x//2).bit_length()-1)+(x&1)) for x in c)
def seed():
    result=set(); direct=seeded()
    src=res2.replay(__import__('json').loads((RES2/'fast-51.json').read_text())).lines
    src2=res2.replay(__import__('json').loads((RES2/'pos-end-51.json').read_text())).lines
    src+=src2+res2.grouping().lines
    assert all(all(any({i//2 for i in range(24) if t>>i&1}<={3*a+h,3*b+h} for a,b in pairing for h in range(3)) for t in c) for c in src if all(t.bit_count()==1 or t&(t-1) for t in c))
    for c in set(src+[std_to_res2(c) for c in direct]): result.update(variants(c))
    result.update(direct)
    return orbit(result)
def span(c):
    a=(0,)
    for e in sorted(c):
        f=e^1
        if f not in a:a+=tuple(q^f for q in a)
    return tuple(sorted(a))
def spanparents(S):
    if len(S)<=1:return
    L=[0];basis=[]
    for s in S:
        if s not in L:basis.append(s);L+=[q^s for q in L]
    for k in range(1,len(L)):
        yield tuple(sorted(v for i,v in enumerate(L) if (i&k).bit_count()%2==0))
if __name__=='__main__':
    P=seed();print('generated',len(P),flush=True)
    # Candidates on no critical assignment cannot occur on a pruned critical path.
    critical=[]
    for a0 in range(4096):
        bad=sum(not any(((a0&(e//2)).bit_count()%2)==(e&1) for e in c) for c in ax)
        if bad==1:critical.append(a0)
    # Restrict to inclusion-minimal critical assignments for each collision/row.
    critical=[a for a in critical if a.bit_count() in [3,4] and (a.bit_count()==3 or all((a>>(3*i)&7).bit_count()==1 for i in range(4)))]
    # Score critical masks only; all proofs are validated separately.
    truth={e:sum(((((a&(e//2)).bit_count()%2)==(e&1))<<i) for i,a in enumerate(critical)) for c in P for e in c}
    ALL=(1<<len(critical))-1
    def fail(c):
        m=ALL
        for e in c:m&=~truth[e]
        return m
    if os.environ.get('BRIDGE'):
        seeds=set(P); K={span(c) for c in seeds};idx=defaultdict(list)
        for c in seeds:
            for x in c:idx[c-{x}].append(x)
        bridge=set()
        for r in seeds:
            rec=set()
            for j in range(len(r)+1):
                for sub in combinations(r,j):
                    sub=F(sub)
                    for x in idx[sub]:
                        if x in r or x^1 in r:continue
                        for n in range(len(sub)+1):
                            for overlap in combinations(sub,n):
                                c=(r-sub)|F(overlap)|{x^1}
                                if c not in seeds:rec.add(c)
            for c in rec:
                if c in bridge or not fail(c):continue
                sp=span(c)
                if 1 in sp:continue
                if sp in K or any(q in K for q in spanparents(sp)):bridge.add(c)
        P=P|bridge;print('bridges',len(bridge),flush=True)
    P=[c for c in P if fail(c)];P.sort(key=lambda x:(len(x),tuple(sorted(x))));ids={c:i for i,c in enumerate(P)}
    print('kept',len(P),'critical',len(critical),flush=True)
    if os.environ.get('EXPORT'):
        tags=sorted(set(x>>1 for c in P for x in c))
        cols={v:i for i,v in enumerate(tags)}
        init=seeded()
        with (D/os.environ['EXPORT']).open('w') as o:
            print(len(P),len(tags),file=o);print(*tags,file=o)
            for i,c in enumerate(P):
                ck=sum(1<<(2*cols[x>>1]+(x&1)) for x in c)
                print(ck,fail(c),c in ax and 1 or 0,c in init[22:] and 1 or 0,c in seeds and 1 or 0,file=o)
        sys.exit(0)
    key=defaultdict(list);sv=[span(c) for c in P]
    for i,sp in enumerate(sv):key[sp].append(i)
    A={ids[c] for c in ax};M=[fail(c) for c in P]
    byres=defaultdict(list)
    for k,c in enumerate(P):
        for x in c:byres[c-{x}].append((x,k))
    edges=[]
    for z,c in enumerate(P):
        if z in A:continue
        ss=[F(s) for j in range(len(c)+1) for s in combinations(c,j)];byleft=defaultdict(list)
        for s in ss:
            for x,k in byres[s]:
                if k!=z:byleft[x].append((s,k))
        for x,left in byleft.items():
            if x&1:continue
            for a,i in left:
                for b,j in byleft.get(x^1,()):
                    if a|b==c and M[z]&~M[i] and M[z]&~M[j] and M[z]&M[i] and M[z]&M[j]:edges.append((z,i,j,x))
        ee=[]
        for sp in (sv[z],*spanparents(sv[z])):
            for i in key.get(sp,[]):
                if i!=z and not P[i]<=c:edges.append((z,i,i,-1))
    dd=seeded();base=[ids[c] for c in dd[22:]]
    tag=os.environ.get('TAG','lin')
    with (D/(tag+'.dat')).open('w') as fp:
        print(len(P),len(edges),len(A),ids[root],len(base),file=fp);print(*A,file=fp);print(*base,file=fp)
        for z,i,j,x in edges:print(z,i,j,file=fp)
    (D/(tag+'.pickle')).write_bytes(pickle.dumps((P,edges)))
    print('edges',len(edges),flush=True)
