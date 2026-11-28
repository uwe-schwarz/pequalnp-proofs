"""Enumerate prime-field projective planes and check independent pin configurations."""
from itertools import combinations
from math import comb

def projective_plane(q):
    labels = [(1, y, z) for y in range(q) for z in range(q)]
    labels += [(0, 1, z) for z in range(q)] + [(0, 0, 1)]
    return [sum(1 << j for j, (x, y, z) in enumerate(labels)
                if (a*x+b*y+c*z)%q == 0) for a,b,c in labels]

def pin_sets(adj,k):
    for selected in combinations(range(len(adj)), k):
        neighborhood=0
        for x in selected:
            neighborhood |= adj[x]
        yield selected, sum(1<<x for x in selected), neighborhood

def exact_floor(q,a,b):
    d=q+1
    n=q*q+q+1
    return n*d-d*q*(a+b)-2*d+a*b*(q-1)+a+b

def residual(adj,blocked_points,blocked_lines):
    return sum((neighbors & ~blocked_points).bit_count()
               for idx,neighbors in enumerate(adj) if not blocked_lines>>idx&1)

def exhaustive(q,a,b):
    adj=projective_plane(q)
    bs=list(pin_sets(adj,b))
    minimum=len(adj)*(q+1)
    cases=0
    for _,a_mask,v in pin_sets(adj,a):
        for _,b_mask,u in bs:
            if a_mask&u:
                continue
            assert not b_mask&v
            cases+=1
            size=residual(adj,u,v)
            minimum=min(minimum,size)
    predicted=exact_floor(q,a,b)
    assert predicted==minimum, (q,a,b,cases,predicted,minimum)
    print(f'PG(2,{q}) |A|={a} |B|={b} independent={cases} minimum={minimum} equality=yes',flush=True)

def construction(q,a,b):
    adj=projective_plane(q)
    n=len(adj)
    base=0
    center=next(p for p in range(n) if not adj[base]>>p&1)
    A=[p for p in range(n) if adj[base]>>p&1][:a]
    B=[l for l in range(n) if adj[l]>>center&1 and all(not adj[l]>>p&1 for p in A)][:b]
    assert len(B)==b
    U,V=0,0
    for l in B: U|=adj[l]
    for p in A: V|=adj[p]
    measured=residual(adj,U,V)
    assert measured==exact_floor(q,a,b)
    print(f'PG(2,{q}) pencils |A|={a} |B|={b} actual={measured} equality=yes',flush=True)

if __name__=='__main__':
    for q in [2,3,5]:
        for a in (1,2):
            for b in (1,2):
                if a+b<=q+1:
                    exhaustive(q,a,b)
    for q in [3,5,7,11,13]:
        for a in range(1,q+1):
            for b in range(1,q+2-a):
                construction(q,a,b)
