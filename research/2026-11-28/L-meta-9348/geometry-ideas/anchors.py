from witt import *
perms=[
(0,1,2,20,16,5,19,11,7,6,18,8,10,3,4,15,14,17,12,9,13),
(0,16,2,15,14,6,5,7,8,19,12,11,10,20,4,3,1,18,17,9,13),
(2,0,1,3,7,14,12,17,15,20,10,5,13,6,11,16,8,4,9,19,18),
(0,1,2,3,14,17,18,11,8,12,19,7,9,20,4,15,16,5,6,10,13)]
def perm_mask(x,p):
    return sum(1<<a for i,a in enumerate(p) if x>>i&1)
ids={x:i for i,(x,_) in enumerate(hyper)}
maps=[]
for p in perms:
    assert sorted(perm_mask(c,p) for c in columns)==sorted(columns)
    maps.append([ids[perm_mask(x,p)] for x,_ in hyper])
triples=[]
for i,r in enumerate(rows):
    elig=[j for j,(x,_) in enumerate(hyper) if x>>i&1]
    triples.extend(z for z in combinations(elig,3) if reduce(or_,(hyper[j][1] for j in z))==full^r)
initial=triples[0]
orbit={initial}
queue=[initial]
for z in queue:
    for p in maps:
        a=tuple(sorted(p[k] for k in z))
        if a not in orbit:
            orbit.add(a);queue.append(a)
assert orbit==set(triples) and len(orbit)==2016
print(*initial)
for x,y in hyper:print(x,y)
# Compute the anchor stabilizer on point labels by Schreier generators.
def compose(p,q):return tuple(p[j] for j in q)
identity=tuple(range(21))
transport={initial:identity}
for z in queue:
    for p,m in zip(perms,maps):
        w=tuple(sorted(m[k] for k in z))
        if w not in transport:transport[w]=compose(p,transport[z])
assert len(transport)==2016
inverse={z:tuple(p.index(i) for i in range(21)) for z,p in transport.items()}
stabilizer={compose(inverse[tuple(sorted(m[k] for k in z))], compose(p,transport[z])) for z in queue for p,m in zip(perms,maps)}
for p in list(stabilizer):
    for q in list(stabilizer):stabilizer.add(compose(p,q))
assert len(stabilizer)==60 and all(compose(p,q) in stabilizer for p in stabilizer for q in stabilizer)
stab=[[ids[perm_mask(x,p)] for x,_ in hyper] for p in stabilizer]
def owner(z):
    x=reduce(int.__and__,(hyper[k][0] for k in z))
    assert x.bit_count()==1
    return x.bit_length()-1
def fits(z,w):
    p,q=owner(z),owner(w)
    return p!=q and all(not (hyper[k][0]>>p&1) or k in z for k in w) and all(not (hyper[k][0]>>q&1) or k in w for k in z)
opts=[z for z in triples if fits(z,initial)]
def moved(z,g):return tuple(sorted(g[k] for k in z))
cases=set()
for z in opts:
    if z!=min(moved(z,g) for g in stab):continue
    group=[g for g in stab if moved(z,g)==z]
    for w in opts:
        if fits(w,z) and w==min(moved(w,g) for g in group):
            cases.add(tuple(sorted((z,w))))
print(len(cases))
for z,w in sorted(cases): print(*z,*w)
