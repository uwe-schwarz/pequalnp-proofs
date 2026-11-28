from pathlib import Path
import sys
D=Path(__file__).parent
p=Path(sys.argv[1])
proof=[tuple(int(i) for i in line.split() if int(i)) for line in p.read_text().splitlines()]
rows=[tuple(range(4*i+1,4*i+5)) for i in range(5)]
pairs=[(-(4*i+h+1),-(4*j+h+1)) for h in range(4) for i in range(5) for j in range(i+1,5)]
def lit(l):
 v=abs(l)-1
 return '((%d, %d), %s)'%(v//4,v%4,'true' if l>0 else 'false')
def var(l):return ('p' if l>0 else 'n')+str(abs(l))
def name(c):return '(∅ : Clause V)' if not c else '({'+', '.join(lit(l) for l in c)+'} : Clause V)'
def initial(q,k):
 if q in rows:return 'Set.mem_union_left _ (Set.mem_union_left _ ⟨%d, by decide⟩)'%rows.index(q)
 if q in pairs:
  i,h=divmod(-q[0]-1,4);j,h2=divmod(-q[1]-1,4);assert h==h2
  return f'Set.mem_union_left _ (Set.mem_union_right _ ⟨{i},{j},{h},by decide,by decide⟩)'
 return f'Set.mem_union_right _ (show {name(q)} ∈ run{k} from by decide +kernel)'
def trace(c,db):
 known={-l:None for l in c}
 while True:
  new=False
  for q in db:
   if any(l in known for l in q):continue
   und=[l for l in q if -l not in known]
   if not und:return known,q
   if len(und)==1:
    l=und[0];known[l]=q;new=True
  assert new,(c,'failed replay')
head='''import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9248
open PEqualNP.ProofComplexity PEqualNP.Search
abbrev V := Fin 5 × Fin 4
def run0 : List (Clause V) := []
'''
s=head
db=rows+pairs
def branches(q,skip,prefix):
 if not q:return prefix+'simp at hl\n'
 t=prefix+'simp only [Finset.mem_insert, Finset.mem_singleton] at hl\n'
 if len(q)==1:
  t+=prefix+'obtain rfl := hl\n'
  return t+prefix+('exact (hne rfl).elim' if q[0]==skip else 'exact '+var(-q[0]))+'\n'
 t+=prefix+'rcases hl with '+' | '.join('rfl' for _ in q)+'\n'
 for e in q:t+=prefix+'· '+('exact (hne rfl).elim' if e==skip else 'exact '+var(-e))+'\n'
 return t
for k,c in enumerate(proof):
 known,d=trace(c,db);need=set()
 def mark(l):
  if l in need:return
  need.add(l)
  if known[l]:
   for z in known[l]:
    if z!=l:mark(-z)
 for l in d:mark(-l)
 s+=f'def c{k} : Clause V := {name(c)}\ndef run{k+1} := c{k} :: run{k}\ndef G{k} := PHP 5 4 ∪ {{D | D ∈ run{k}}}\ndef A{k} := negLit \'\' (↑c{k} : Set (Literal V))\n'
 s+=f'set_option maxRecDepth 10000 in\ntheorem step{k} : IsRUP G{k} c{k} := by\n  show ∃ D ∈ G{k}, ∀ l ∈ D, UPForces G{k} A{k} (negLit l)\n'
 for l,q in known.items():
  if l not in need:continue
  s+=f'  have {var(l)} : UPForces G{k} A{k} {lit(l)} := '
  if q is None:s+=f'UPForces.hyp ⟨{lit(-l)}, Finset.mem_coe.2 (by decide), rfl⟩\n';continue
  s+=f'by\n    refine UPForces.unit (D := {name(q)}) ({initial(q,k)}) (by decide) ?_\n    intro z hl hne\n'
  s+=branches(q,l,'    ')
 s+=f'  refine ⟨{name(d)}, {initial(d,k)}, ?_⟩\n  intro z hl\n'+branches(d,None,'  ')
 prev='IsRUPRun.nil' if k==0 else 'proof'+str(k)
 s+=f'theorem proof{k+1} : IsRUPRun (PHP 5 4) run{k+1} := IsRUPRun.learn {prev} step{k}\n\n'
 db=db+[c]
assert proof[-1]==()
N=len(proof)
s+=f'theorem upper : ∃ ρ : List (Clause V), IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ {N} :=\n  ⟨run{N},proof{N},List.Mem.head _,by decide⟩\nend PEqualNP.Outside.L_meta_9248\n'
(D/(sys.argv[2] if len(sys.argv)>2 else 'Upper.lean')).write_text(s)
print('replayed',N,'learned clauses, ending at empty')
