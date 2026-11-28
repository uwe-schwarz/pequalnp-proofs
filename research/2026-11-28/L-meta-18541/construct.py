from pathlib import Path
from functools import reduce
from collections import defaultdict
d=Path(__file__).parent
ns='PEqualNP.Outside.L_meta_18541'
official=d/'L_meta_18541.lean'
old=official.read_text()
main=old[old.rindex('\ntheorem '+ns+' :'):]
claim=main.split(' := by')[0].split(' : ',1)[1]
D=(0,1,3,9)
ids=range(13)
E=[(p,l) for p in ids if p not in D for l in range(1,13) if (p-l)%13 in D]
nb=lambda p:[l for l in range(1,13) if (p-l)%13 in D]
g=[]
def gate(op,a,b):
 assert a!=b
 out=26+len(g);g.append((op,a,b));return out
def disj(xs):return reduce(lambda a,b:gate('or',a,b),xs)
ports={p:disj([13+l for l in nb(p)]) for p in D}
out=disj([gate('and',p,disj([13+l for l in nb(p)])) for p in ids if p not in D])
assert len(g)==52
ref=(d.parent/'L-meta-9829'/'L_meta_9829.lean').read_text()
cert=ref[ref.index('def step (w : List Bool)'):ref.index('set_option maxRecDepth 12000',ref.index('def step (w : List Bool)'))]
s='import Mathlib\nimport PEqualNP.Defs\n\nnamespace '+ns+'\n\nopen PEqualNP.CircuitLowerBounds PEqualNP.HeptadCover PEqualNP.BlindGate\n\n'+cert
s+='def rows : List (Fin 13 × Fin 13) := ['+', '.join(f'({p},{l})' for p,l in E)+']\n'
s+='''lemma included : ∀ p l, (p,l) ∈ rows ↔ p ∉ singerLines3 0 ∧ l ≠ 0 ∧ p ∈ singerLines3 l := by decide +kernel
def labels (p : Fin 13) : List (Fin 13) := match p.val with
'''
for p in D:s+=f'  | {p} => {nb(p)}\n'
s+='  | _ => []\n'
s+='''lemma direction : ∀ p ∈ singerLines3 0, ∀ l, l ∈ labels p ↔ l ≠ 0 ∧ p ∈ singerLines3 l := by decide +kernel
def response (x : Fin 26 → Bool) :=
  rows.any (fun e => x (Fin.castAdd 13 e.1) && x (Fin.natAdd 13 e.2))
def light (p : Fin 13) (x : Fin 26 → Bool) := (labels p).any (fun l => x (Fin.natAdd 13 l))
lemma response_true (x : Fin 26 → Bool) : response x = true ↔
    ∃ p l, p ∉ singerLines3 0 ∧ l ≠ 0 ∧ p ∈ singerLines3 l ∧
      x (Fin.castAdd 13 p) = true ∧ x (Fin.natAdd 13 l) = true := by
  simp only [response,List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨p,l⟩, h, hp, hl⟩
    obtain ⟨ho,hn,hi⟩ := (included p l).mp h
    exact ⟨p,l,ho,hn,hi,hp,hl⟩
  · rintro ⟨p,l,ho,hn,hi,hp,hl⟩
    exact ⟨(p,l),(included p l).mpr ⟨ho,hn,hi⟩,hp,hl⟩
lemma light_true (p : Fin 13) (hp : p ∈ singerLines3 0) (x : Fin 26 → Bool) :
    light p x = true ↔ ∃ l, l ≠ 0 ∧ p ∈ singerLines3 l ∧ x (Fin.natAdd 13 l) = true := by
  simp only [light,List.any_eq_true,direction p hp]
  constructor
  · rintro ⟨l,⟨ha,hb⟩,hc⟩
    exact ⟨l,ha,hb,hc⟩
  · rintro ⟨l,ha,hb,hc⟩
    exact ⟨l,⟨ha,hb⟩,hc⟩
'''
s+='def C : Circuit := ⟨[\n'+',\n'.join(f'  ⟨.{op},[{a},{b}]⟩' for op,a,b in g)+f'],{out}⟩\n'
s+='def port (p : Fin 13) : ℕ := match p.val with\n'+''.join(f'  | {p} => {w}\n' for p,w in ports.items())+'  | _ => 0\n'
s+='''set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma semantics (x : Fin 26 → Bool) :
    C.eval (List.ofFn x) = response x ∧
    ∀ p ∈ singerLines3 0, wireValue C 26 x (port p) = light p x := by
'''
def term(w):return f'(x {w})' if w<26 else f'y{w-26}'
for i,(op,a,b) in enumerate(g):s+=f'  let y{i} := GateOp.{op}.eval [{term(a)},{term(b)}]\n'
s+='  let table : List Bool := ['+', '.join(term(i) for i in range(26+len(g)))+']\n'
s+='''  let B (i : ℕ) := table.getD i false
  have c : certified B 26 C.gates := by repeat' first | apply And.intro | rfl | trivial
  have inputs : ∀ i < (List.ofFn x).length, (List.ofFn x).getD i false = B i := by
    intro i hi
    have hl : i < 26 := by simpa using hi
    interval_cases i <;> rfl
  have values := agrees B C.gates (List.ofFn x) (by simpa only [List.length_ofFn] using c) inputs
  constructor
'''
def clauses(w):
 out=set()
 def visit(i):
  if i<26 or i in out:return
  out.add(i)
  for j in g[i-26][1:]:visit(j)
 visit(w)
 return ', '.join(term(k) for k in sorted(out,reverse=True))
def expansion(w,main):
 where='response, rows' if main else 'light, labels'
 extra='Bool.and_or_distrib_left, ' if main else ''
 return f'    simp only [{where}, {clauses(w)}, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.and_true, {extra}Bool.or_assoc]\n    all_goals first | rfl | ac_rfl\n'
s+=f'  · change (C.gates.foldl step (List.ofFn x)).getD {out} false = _\n    rw [values {out} (by simp only [List.length_ofFn]; decide)]\n    change {term(out)} = _\n'+expansion(out,True)
s+='  · intro p hp\n    have split : ∀ p ∈ singerLines3 0, p = 0 ∨ p = 1 ∨ p = 3 ∨ p = 9 := by decide +kernel\n    rcases split p hp with rfl | rfl | rfl | rfl\n'
for p,w in ports.items():
 s+=f'    · change (C.gates.foldl step (List.ofFn x)).getD {w} false = _\n      rw [values {w} (by simp only [List.length_ofFn]; decide)]\n      change {term(w)} = ({nb(p)} : List (Fin 13)).any (fun l => x (Fin.natAdd 13 l))\n'+''.join('  '+l+'\n' for l in expansion(w,False).splitlines())
s+='\ntheorem near52 : '+claim.replace('(50 : ℕ)','(52 : ℕ)')+''' := by
  refine ⟨C,port,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro x
  obtain ⟨hm,hs⟩ := semantics x
  exact ⟨hm ▸ response_true x,fun p hp => (hs p hp) ▸ light_true p hp x⟩
'''
(d/'Generated52.lean').write_text(s+'\nend '+ns+'\n'+main)
