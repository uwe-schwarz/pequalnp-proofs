from pathlib import Path
d=Path(__file__).resolve().parent
hit=[];halves=[]
for line in (d/'helper-witnesses.txt').read_text().splitlines():
 if line.startswith('CERT'):
  l,r=line[4:].split(':');hit.append((list(map(int,l.split())),int(r)))
 elif line.startswith('HALF'):halves.append(list(map(int,line.split()[1:])))
def cubes(h):
 bank=list(h)+[1<<i for i in range(8)]
 def cube(s):
  return sum(1<<x for x in range(16) if not any((s>>i)&1 and (i%2)!=(x>>(i//2)&1) for i in range(8)))
 # fourhelpers assigns even sides to zero, odd to one.
 return {cube(a|b) for a in bank for b in bank}
def s(xs):return '['+', '.join(map(str,xs))+']'
def case(h):
 ws=cubes(h);marks=[]
 for j in range(8):
  opp=sum(1<<x for x in range(16) if (x>>(j//2)&1)!=j%2)
  bad=[1<<i for i in range(16) if (opp>>i)&1 and (1<<i) not in ws]
  assert len(bad)>=3 or (len(bad)==2 and sum(bad) not in ws)
  marks.append(sum(bad[:3]))
 return '  ('+s(h)+', '+s(marks)+')'
for h,m in hit:
 assert m.bit_count()<=7 and all(not q or q&m for q in cubes(h))
out='''import Mathlib

namespace PEqualNP.Outside.CrownFourHelpers

def raw : List Nat := [1, 2, 4, 8, 16, 32, 64, 128]

def cube (s : Nat) : Nat :=
  (List.range 16).foldl (fun m x =>
    if (List.range 8).all (fun i => !s.testBit i || decide (x.testBit (i / 2) = i.testBit 0))
    then m ||| (1 <<< x) else m) 0

def choices (h : List Nat) : List Nat :=
  let c := (raw ++ h).map cube
  c.flatMap fun a => c.map fun b => a &&& b

def cardinality (s : Nat) : Nat :=
  ((List.range 16).filter fun i => s.testBit i).length

def hits (entry : List Nat × Nat) : Bool :=
  decide (cardinality entry.2 ≤ 7) &&
    (choices entry.1).all fun w => decide (w = 0) || decide (w &&& entry.2 ≠ 0)

def blockedHalf (available : List Nat) (j missing : Nat) : Bool :=
  let half := cube (1 <<< (j ^^^ 1))
  decide (missing &&& half = missing) &&
    (List.range 16).all (fun i => !missing.testBit i || !available.contains (1 <<< i)) &&
    (decide (3 ≤ cardinality missing) ||
      (decide (cardinality missing = 2) && !available.contains missing))

def blocks (entry : List Nat × List Nat) : Bool :=
  let a := choices entry.1
  decide (entry.2.length = 8) &&
    ((List.range 8).zip entry.2).all fun p => blockedHalf a p.1 p.2

'''
def emit(name,pred,ls,typ,chunk=20):
 global out
 for g,j in enumerate(range(0,len(ls),chunk)):
  out+=f'def {name}{g} : List (List Nat × {typ}) := [\n'+',\n'.join(ls[j:j+chunk])+'\n]\n\n'
  out+=f'set_option maxRecDepth 32768 in\nset_option maxHeartbeats 3200000 in\ntheorem checked_{name}{g} : {name}{g}.all {pred} = true := by decide +kernel\n\n'
emit('hitting','hits',['  ('+s(h)+', '+str(m)+')' for h,m in hit],'Nat')
emit('singleHalf','blocks',[case(h) for h in halves],'List Nat',8)
out+='end PEqualNP.Outside.CrownFourHelpers\n'
(d/'CrownFourHelpers.lean').write_text(out)
print('hitting certificates',len(hit),'half-cube banks',len(halves))
