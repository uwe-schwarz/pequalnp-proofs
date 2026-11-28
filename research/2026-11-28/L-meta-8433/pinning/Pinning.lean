import PEqualNP.Outside.L_meta_4592

namespace PEqualNP.Outside.L_meta_8433_pinning
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.GenericRejection PEqualNP.SyntacticMultilinear PEqualNP.CrossAnd
open PEqualNP.Outside.L_meta_4592

variable {n : ℕ} {C : Circuit}

abbrev lines (n : ℕ) := Finset.map (Fin.natAddEmb n) (Finset.univ : Finset (Fin n))

def Small (w : ℕ) (X Y : Finset (Fin n)) : Prop :=
  ∃ P ⊆ X, ∃ L ⊆ Y, P.card ≤ 1 ∧ L.card ≤ 1 ∧ wval n C w P L = true

private theorem combine {a b : ℕ} {X Y : Finset (Fin n)}
    (ma : a < n+n+C.gates.length) (mb : b < n+n+C.gates.length)
    (pureA : Disjoint (support (n+n) C a) (lines n))
    (pureB : support (n+n) C b ⊆ lines n)
    (sa : Small (C := C) a X Y) (sb : Small (C := C) b X Y) :
    ∃ P ⊆ X, ∃ L ⊆ Y, P.card ≤ 1 ∧ L.card ≤ 1 ∧
      wval n C a P L = true ∧ wval n C b P L = true := by
  obtain ⟨P,hP,U,_,pc,_,fa⟩ := sa
  obtain ⟨V,_,L,hL,_,lc,fb⟩ := sb
  refine ⟨P,hP,L,hL,pc,lc,?_,?_⟩
  · rw [← fa]
    apply wval_eq_of_support a ma
    intro k hk
    exact ⟨fun _ _ => Iff.rfl,fun l e => False.elim
      (Finset.disjoint_left.mp pureA hk (e ▸ fin_natAdd_mem_M l))⟩
  · rw [← fb]
    apply wval_eq_of_support b mb
    intro k hk
    exact ⟨fun p e => False.elim (fin_castAdd_not_mem_M p (e ▸ pureB hk)),fun _ _ => Iff.rfl⟩

/-- Every true wire strictly before the first crossed gate has a subassignment
with at most one point and one line on which it is still true. -/
theorem smallWitnessBefore {cut : ℕ}
    (prefixMono : ∀ j (hj : j < C.gates.length), j < cut →
      C.gates[j].op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ C.gates[j].inputs.length ≤ 2)
    (noCross : ∀ j < cut, ¬ IsCrossAnd (n+n) (lines n) C j)
    (w : ℕ) (before : w < n+n+cut) (X Y : Finset (Fin n))
    (fires : wval n C w X Y = true) : Small (C := C) w X Y := by
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    by_cases hp : w < n
    · rw [wval_lt_in C w (by omega), incidenceInput_getD_left _ _ _ hp] at fires
      let p : Fin n := ⟨w,hp⟩
      refine ⟨{p},Finset.singleton_subset_iff.mpr (of_decide_eq_true fires),∅,by simp,by simp,by simp,?_⟩
      rw [wval_lt_in C w (by omega), incidenceInput_getD_left _ _ _ hp]
      simp [p]
    by_cases hl : w < n+n
    · rw [wval_lt_in C w hl, incidenceInput_getD_right _ _ _ (by omega) hl] at fires
      let l : Fin n := ⟨w-n,by omega⟩
      refine ⟨∅,by simp,{l},Finset.singleton_subset_iff.mpr (of_decide_eq_true fires),by simp,by simp,?_⟩
      rw [wval_lt_in C w hl, incidenceInput_getD_right _ _ _ (by omega) hl]
      simp [l]
    by_cases endWire : n+n+C.gates.length ≤ w
    · rw [wval_ge_end C w endWire] at fires
      contradiction
    let j := w-(n+n)
    have hj : j < C.gates.length := by dsimp [j]; omega
    have ew : w = n+n+j := by dsimp [j]; omega
    have smaller (u : ℕ) (hu : u < n+n+j) (f : wval n C u X Y = true) :
        Small (C := C) u X Y := ih u (by omega) (by omega) f
    obtain ⟨ops,arity⟩ := prefixMono j hj (by omega)
    rw [ew,wval_gate C j hj] at fires
    rcases ops with op | op
    · cases args : C.gates[j].inputs with
      | nil =>
        refine ⟨∅,by simp,∅,by simp,by simp,by simp,?_⟩
        rw [ew,wval_gate C j hj,args,op]; rfl
      | cons a rest =>
        cases rest with
        | nil =>
          simp [op,args,GateOp.eval] at fires
          obtain ⟨P,hP,L,hL,pc,lc,ha⟩ := smaller a fires.1 fires.2
          refine ⟨P,hP,L,hL,pc,lc,?_⟩
          simp [ew,wval_gate C j hj,args,op,GateOp.eval,fires.1,ha]
        | cons b rest =>
          have er : rest = [] := by
            rw [args] at arity
            simp at arity
            exact arity
          subst rest
          simp [op,args,GateOp.eval] at fires
          obtain ⟨⟨av,atru⟩,bv,btru⟩ := fires
          have sA := smaller a av atru
          have sB := smaller b bv btru
          have split := crossAnd_split hj (noCross j (by omega)) op a b args
          simp only [operandSupport,ite_eq_left av,ite_eq_left bv] at split
          have merged : ∃ P ⊆ X, ∃ L ⊆ Y, P.card ≤ 1 ∧ L.card ≤ 1 ∧
              wval n C a P L = true ∧ wval n C b P L = true := by
            rcases split with (empty | empty) | side | side
            · obtain ⟨P,hP,L,hL,pc,lc,hb⟩ := sB
              exact ⟨P,hP,L,hL,pc,lc,
                (wval_const_of_empty_support (by omega) empty P L).trans
                ((wval_const_of_empty_support (by omega) empty X Y).symm.trans atru),hb⟩
            · obtain ⟨P,hP,L,hL,pc,lc,ha⟩ := sA
              exact ⟨P,hP,L,hL,pc,lc,ha,
                (wval_const_of_empty_support (by omega) empty P L).trans
                ((wval_const_of_empty_support (by omega) empty X Y).symm.trans btru)⟩
            · exact combine (by omega) (by omega) side.1 side.2 sA sB
            · obtain ⟨P,hP,L,hL,pc,lc,hb,ha⟩ := combine (by omega) (by omega) side.1 side.2 sB sA
              exact ⟨P,hP,L,hL,pc,lc,ha,hb⟩
          obtain ⟨P,hP,L,hL,pc,lc,ha,hb⟩ := merged
          refine ⟨P,hP,L,hL,pc,lc,?_⟩
          simp [ew,wval_gate C j hj,args,op,GateOp.eval,av,bv,ha,hb]
    · change C.gates[j].op = GateOp.or at op
      simp [op,GateOp.eval] at fires
      obtain ⟨a,ha,av,atru⟩ := fires
      obtain ⟨P,hP,L,hL,pc,lc,hf⟩ := smaller a av atru
      refine ⟨P,hP,L,hL,pc,lc,?_⟩
      rw [ew,wval_gate C j hj,op]
      simpa [GateOp.eval] using
        (show ∃ a ∈ C.gates[j].inputs, a < n+n+j ∧ wval n C a P L = true from ⟨a,ha,av,hf⟩)

/-- On a false input a firing prefix operand supplies at most two pins.
Every extension of these pins keeps the operand true. -/
theorem negativePins {cut w : ℕ} (S : Fin n → Finset (Fin n)) (mono : Monotone2 C)
    (noCross : ∀ j < cut, ¬ IsCrossAnd (n+n) (lines n) C j)
    (X Y : Finset (Fin n)) (neg : IsFalseInput S X Y)
    (fires : (if w < n+n+cut then wval n C w X Y else false) = true) :
    ∃ P ⊆ X, ∃ L ⊆ Y, P.card ≤ 1 ∧ L.card ≤ 1 ∧ IsFalseInput S P L ∧
      ∀ U V, P ⊆ U → L ⊆ V → wval n C w U V = true := by
  split at fires
  next valid =>
    obtain ⟨P,hP,L,hL,pc,lc,hf⟩ := smallWitnessBefore
      (fun _ hj _ => mono _ (List.getElem_mem hj)) noCross w valid X Y fires
    exact ⟨P,hP,L,hL,pc,lc,(fun l hl => Finset.disjoint_of_subset_right hP (neg l (hL hl))),
      fun _ _ hu hv => wval_mono mono hu hv w hf⟩
  next => contradiction

/-- The line and point labels stay in their original universes. The masked-off
vertices are isolated in the residual incidence structure. -/
def availablePoints (S : Fin n → Finset (Fin n)) (P L : Finset (Fin n)) :=
  Finset.univ.filter fun p => p ∉ P ∧ ∀ l ∈ L, p ∉ S l

def availableLines (S : Fin n → Finset (Fin n)) (P L : Finset (Fin n)) :=
  Finset.univ.filter fun l => l ∉ L ∧ Disjoint (S l) P

def residual (S : Fin n → Finset (Fin n)) (P L : Finset (Fin n)) (l : Fin n) :=
  if l ∈ availableLines S P L then S l ∩ availablePoints S P L else ∅

theorem pinIncidence (S : Fin n → Finset (Fin n)) (P L X Y : Finset (Fin n))
    (neg : IsFalseInput S P L) :
    incidenceFun S (P ∪ (X ∩ availablePoints S P L)) (L ∪ (Y ∩ availableLines S P L)) =
      incidenceFun (residual S P L) X Y := by
  unfold incidenceFun
  congr 1
  apply propext
  constructor
  · rintro ⟨p,hp,l,hl,inc⟩
    rcases Finset.mem_union.mp hp with pin | free
    · rcases Finset.mem_union.mp hl with line | active
      · exact (Finset.disjoint_left.mp (neg l line) inc pin).elim
      · have dj := (Finset.mem_filter.mp (Finset.mem_inter.mp active).2).2.2
        exact (Finset.disjoint_left.mp dj inc pin).elim
    · obtain ⟨px,avail⟩ := Finset.mem_inter.mp free
      rcases Finset.mem_union.mp hl with line | active
      · exact ((Finset.mem_filter.mp avail).2.2 l line inc).elim
      · obtain ⟨ly,al⟩ := Finset.mem_inter.mp active
        exact ⟨p,px,l,ly,by simp [residual,al,inc,avail]⟩
  · rintro ⟨p,hp,l,hl,h⟩
    by_cases al : l ∈ availableLines S P L
    · obtain ⟨inc,avail⟩ : p ∈ S l ∧ p ∈ availablePoints S P L := by simpa [residual,al] using h
      exact ⟨p,Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp,avail⟩),
        l,Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hl,al⟩),inc⟩
    · simp [residual,al] at h

end PEqualNP.Outside.L_meta_8433_pinning
