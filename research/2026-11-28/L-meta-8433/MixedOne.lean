import PEqualNP.Outside.L_meta_4592

namespace PEqualNP.Outside.L_meta_8433_mixed
open PEqualNP.CircuitLowerBounds PEqualNP.CrossAnd PEqualNP.MetaComplexity.NestedCover
open PEqualNP.SyntacticMultilinear

-- An AND reading any live second operand and one mixed operand must be a cross AND.
-- Writing this symmetrically handles both operand orders without reordering a gate.
theorem mixedInputForcesCross {n j : Nat} (M : Finset (Fin n)) (C : Circuit) (a b : Nat)
    (op : (gateAt C j).op = .and) (args : (gateAt C j).inputs = [a,b])
    (liveA : (operandSupport n C j a).Nonempty) (liveB : (operandSupport n C j b).Nonempty)
    (mixed :
      ((operandSupport n C j a ∩ M).Nonempty ∧ (operandSupport n C j a \ M).Nonempty) ∨
      ((operandSupport n C j b ∩ M).Nonempty ∧ (operandSupport n C j b \ M).Nonempty)) :
    IsCrossAnd n M C j := by
  refine ⟨op,by rw [args]; rfl,?_⟩
  simp only [args,List.getD_cons_zero,List.getD_cons_succ]
  rcases mixed with mixed | mixed
  · obtain ⟨x,hx⟩ := liveB
    by_cases hxM : x ∈ M
    · exact Or.inl ⟨mixed.1,x,Finset.mem_inter.mpr ⟨hx,hxM⟩⟩
    · exact Or.inr ⟨mixed.2,x,Finset.mem_sdiff.mpr ⟨hx,hxM⟩⟩
  · obtain ⟨x,hx⟩ := liveA
    by_cases hxM : x ∈ M
    · exact Or.inl ⟨⟨x,Finset.mem_inter.mpr ⟨hx,hxM⟩⟩,mixed.1⟩
    · exact Or.inr ⟨⟨x,Finset.mem_sdiff.mpr ⟨hx,hxM⟩⟩,mixed.2⟩

variable {n : Nat} (S : Fin n → Finset (Fin n))

def exceptions (A : Finset (Fin n)) := Finset.univ.filter (fun l => A ⊆ S l)

-- Arbitrarily many points and lines may be active in the soundness hypothesis.
theorem perLine (A B D : Finset (Fin n))
    (sound : ∀ X Y : Finset (Fin n), (∃ a ∈ A, a ∈ X) → (∃ b ∈ B, b ∈ X) →
      (∃ l ∈ D, l ∈ Y) → ∃ p ∈ X, ∃ l ∈ Y, p ∈ S l) :
    ∀ l ∈ D, A ⊆ S l ∨ B ⊆ S l := by
  intro l hl
  by_contra! bad
  obtain ⟨a,ha,ha'⟩ := Finset.not_subset.mp bad.1
  obtain ⟨b,hb,hb'⟩ := Finset.not_subset.mp bad.2
  have h := sound {a,b} {l} ⟨a,ha,by simp⟩ ⟨b,hb,by simp⟩ ⟨l,hl,by simp⟩
  simp [ha',hb'] at h

theorem atMostOne (thin : ∀ l m : Fin n, l ≠ m → (S l ∩ S m).card ≤ 1)
    (A : Finset (Fin n)) (large : 2 ≤ A.card) : (exceptions S A).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro l hl m hm
  by_contra ne
  have sub : A ⊆ S l ∩ S m := Finset.subset_inter
    (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hm).2
  have h := (Finset.card_le_card sub).trans (thin l m ne)
  omega

-- An unsafe rectangle that contributes an incidence from A has at most one
-- nonexceptional line. Its existing point subtotal can be wired to that raw line.
theorem repairRectangle (thin : ∀ l m : Fin n, l ≠ m → (S l ∩ S m).card ≤ 1)
    (A B D : Finset (Fin n)) (ok : ∀ l ∈ D, A ⊆ S l ∨ B ⊆ S l) :
    (∀ l ∈ D, B ⊆ S l) ∨ Disjoint A B ∨
    ((D \ exceptions S A).card ≤ 1 ∧ ∀ l ∈ D \ exceptions S A, B ⊆ S l) := by
  classical
  by_cases safe : ∀ l ∈ D, B ⊆ S l
  · exact Or.inl safe
  by_cases dj : Disjoint A B
  · exact Or.inr (Or.inl dj)
  obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp dj
  push Not at safe
  obtain ⟨l,hl,hbad⟩ := safe
  have hA := (ok l hl).resolve_right hbad
  obtain ⟨b,hb',hbl⟩ := Finset.not_subset.mp hbad
  have large : 2 ≤ B.card := Finset.one_lt_card.mpr ⟨a,hb,b,hb',fun e => hbl (e ▸ hA ha)⟩
  have lines : ∀ m ∈ D \ exceptions S A, B ⊆ S m := by
    intro m hm
    obtain ⟨hd,hn⟩ := Finset.mem_sdiff.mp hm
    exact (ok m hd).resolve_left (fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have sub : D \ exceptions S A ⊆ exceptions S B := fun m hm =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,lines m hm⟩
  exact Or.inr (Or.inr ⟨(Finset.card_le_card sub).trans (atMostOne S thin B large),lines⟩)

-- At the old rectangular AND gate, the repaired line operand is either the original
-- wire, a single raw line or false. This describes the retained line sets uniformly.
def retainedLines (A B D : Finset (Fin n)) : Finset (Fin n) :=
  if ∀ l ∈ D, B ⊆ S l then D else if Disjoint A B then ∅ else D \ exceptions S A

theorem retainedSound (A B D : Finset (Fin n)) (ok : ∀ l ∈ D, A ⊆ S l ∨ B ⊆ S l) :
    ∀ l ∈ retainedLines S A B D, B ⊆ S l := by
  intro l hl
  unfold retainedLines at hl
  split at hl
  next h => exact h l hl
  split at hl
  next _ => simp at hl
  obtain ⟨hd,he⟩ := Finset.mem_sdiff.mp hl
  exact (ok l hd).resolve_left (fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem retainPair (A B D : Finset (Fin n)) {p l : Fin n}
    (hA : p ∈ A) (hB : p ∈ B) (hl : l ∈ D) :
    l ∈ retainedLines S A B D ∨ l ∈ exceptions S A := by
  classical
  by_cases he : l ∈ exceptions S A
  · exact Or.inr he
  left
  have overlap : ¬ Disjoint A B := Finset.not_disjoint_iff.mpr ⟨p,hA,hB⟩
  unfold retainedLines
  split
  next h => exact hl
  simpa only [ite_eq_right overlap] using Finset.mem_sdiff.mpr ⟨hl,he⟩

theorem retainedWire (thin : ∀ l m : Fin n, l ≠ m → (S l ∩ S m).card ≤ 1)
    (A B D : Finset (Fin n)) (ok : ∀ l ∈ D, A ⊆ S l ∨ B ⊆ S l) :
    retainedLines S A B D = D ∨ (retainedLines S A B D).card ≤ 1 := by
  classical
  by_cases hs : ∀ l ∈ D, B ⊆ S l
  · exact Or.inl (ite_eq_left hs)
  by_cases hd : Disjoint A B
  · exact Or.inr (by simp [retainedLines,hs,hd])
  obtain ⟨cap,_⟩ := ((repairRectangle S thin A B D ok).resolve_left hs).resolve_left hd
  exact Or.inr (by simpa [retainedLines,hs,hd] using cap)

open PEqualNP.Outside.L_meta_4592 PEqualNP.MetaComplexity PEqualNP.GenericRejection

def mixedWire {k : Nat} (M : Finset (Fin k)) (C : Circuit) (w : Nat) :=
  (support k C w ∩ M).Nonempty ∧ (support k C w \ M).Nonempty

-- Actual wire reads along a path, omitting edges into the distinguished AND.
def readOff (k stop : Nat) (C : Circuit) (u v : Nat) : Prop :=
  ∃ j : Fin C.size, j.val ≠ stop ∧ v = k + j.val ∧ u < k+j.val ∧ u ∈ C.gates[j.val].inputs

theorem mixedPath {n stop : Nat} (M : Finset (Fin (n+n))) (C : Circuit)
    (mono : Monotone2 C)
    (trim : ∀ j : Fin C.size, ∃ a b : Nat, C.gates[j.val].inputs = [a,b] ∧
      (operandSupport (n+n) C j.val a).Nonempty ∧ (operandSupport (n+n) C j.val b).Nonempty)
    (onlyCross : ∀ j : Fin C.size, j.val ≠ stop → ¬ IsCrossAnd (n+n) M C j.val)
    {start finish : Nat} (isMixed : mixedWire M C start)
    (path : Relation.ReflTransGen (readOff (n+n) stop C) start finish) :
    mixedWire M C finish ∧ ∀ X Y, wval n C start X Y = true → wval n C finish X Y = true := by
  induction path with
  | refl => exact ⟨isMixed,fun _ _ h => h⟩
  | @tail u v _ last ih =>
    obtain ⟨j,away,rfl,valid,mem⟩ := last
    obtain ⟨a,b,inputs,liveA,liveB⟩ := trim j
    have map : operandSupport (n+n) C j.val u = support (n+n) C u := ite_eq_left valid
    have sub : support (n+n) C u ⊆ support (n+n) C (n+n+j.val) :=
      map ▸ operandSupport_subset j.isLt mem
    have both := ih.1
    have hj : j.val < C.gates.length := j.isLt
    have gate : gateAt C j.val = C.gates[j.val]'hj := by
      simp [gateAt,List.getD,hj]
    have o : (C.gates[j.val]'hj).op = .or := by
      rcases (mono _ (List.getElem_mem hj)).1 with h | h
      · exfalso
        apply onlyCross j away
        apply mixedInputForcesCross M C a b (gate ▸ h) (gate ▸ inputs) liveA liveB
        rcases List.mem_cons.mp (inputs ▸ mem) with e | e
        · left; rw [←e,map]; exact both
        · right; have eq := List.mem_singleton.mp e; rw [←eq,map]; exact both
      · exact h
    constructor
    · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := both
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_inter.mp ha
      obtain ⟨hb₁,hb₂⟩ := Finset.mem_sdiff.mp hb
      exact ⟨⟨a,Finset.mem_inter.mpr ⟨sub ha₁,ha₂⟩⟩,⟨b,Finset.mem_sdiff.mpr ⟨sub hb₁,hb₂⟩⟩⟩
    · intro X Y h
      rw [wval_gate C j.val hj X Y,o]
      change (_ : List Bool).any id = true
      apply List.any_eq_true.mpr
      exact ⟨true,List.mem_map.mpr ⟨u,mem,by simp [valid,ih.2 X Y h]⟩,rfl⟩

theorem unsafeHasNoBypass {n stop : Nat} (M : Finset (Fin (n+n))) (C : Circuit)
    (mono : Monotone2 C)
    (trim : ∀ j : Fin C.size, ∃ a b : Nat, C.gates[j.val].inputs = [a,b] ∧
      (operandSupport (n+n) C j.val a).Nonempty ∧ (operandSupport (n+n) C j.val b).Nonempty)
    (onlyCross : ∀ j : Fin C.size, j.val ≠ stop → ¬ IsCrossAnd (n+n) M C j.val)
    {S : Fin n → Finset (Fin n)} (comp : ComputesIncidence S C) {u : Nat}
    (isMixed : mixedWire M C u) {X Y : Finset (Fin n)}
    (bad : wval n C u X Y = true) (negative : incidenceFun S X Y = false) :
    ¬ Relation.ReflTransGen (readOff (n+n) stop C) u C.output := by
  intro path
  have h := (mixedPath M C mono trim onlyCross isMixed path).2 X Y bad
  change C.eval (incidenceInput X Y) = true at h
  rw [comp X Y,negative] at h
  contradiction

end PEqualNP.Outside.L_meta_8433_mixed
