import PEqualNP.Outside.L_meta_7259
import PEqualNP.Outside.L_meta_18976
import PEqualNP.Outside.R_meta_17405_821

namespace PEqualNP.Outside.L_meta_18974_geometry
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev I (p l : Fin 13) := ∃ d ∈ ([0,1,3,9] : List (Fin 13)), p=l+d
def hits (x : Fin 26 → Bool) : Bool :=
  decide (∃ p l : Fin 13, I p l ∧ x (Fin.castAdd 13 p) = true ∧ x (Fin.natAdd 13 l) = true)
def bits (S T : Finset (Fin 13)) : Fin 26 → Bool :=
  Fin.append (fun p => decide (p ∈ S)) (fun l => decide (l ∈ T))
def read (C : Circuit) (S T : Finset (Fin 13)) := circuitFun 26 C (bits S T)
def freeP (S : Finset (Fin 13)) := Finset.univ.filter (fun l => ∀ p ∈ S, ¬ I p l)
def freeL (T : Finset (Fin 13)) := Finset.univ.filter (fun p => ∀ l ∈ T, ¬ I p l)
def full : Prop := ∃ C, Monotone2 C ∧ C.size ≤ 63 ∧ ∀ x : Fin 26 → Bool, circuitFun 26 C x = hits x
def orbitTest : Prop := (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.MetaComplexity.Monotone2 x1 ∧     x1.size ≤ (63 : ℕ) ∧       ∀ x2 ∈ [(67117057 : ℕ), (67239937 : ℕ), (67100672 : ℕ), (25018369 : ℕ), (7962627 : ℕ), (24444933 : ℕ), (7405575 : ℕ), (6815755 : ℕ), (23330829 : ℕ), (5799955 : ℕ), (22282261 : ℕ), (21757977 : ℕ), (19988517 : ℕ), (19415081 : ℕ), (6619269 : ℕ), (2179233 : ℕ)],         ∀ x4 ∈ [(1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))],           ∀ (x6 : Fin (13 : ℕ)) (x7 : Bool),             have x8 : Fin (13 : ℕ) → Bool := fun (x8 : Fin (13 : ℕ)) => x2.testBit ↑(x4 * x8 + x6);             have x9 : Fin (13 : ℕ) → Bool := fun (x9 : Fin (13 : ℕ)) => x2.testBit (↑(x4 * x9 + x6) + (13 : ℕ));             PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x1 (if x7 = Bool.true then Fin.append (fun (x10 : Fin (13 : ℕ)) => x9 (-x10)) fun (x10 : Fin (13 : ℕ)) => x8 (-x10) else Fin.append x8 x9) = x2.testBit (26 : ℕ))

lemma readMono (C : Circuit) (hm : Monotone2 C) {s t u v : Finset (Fin 13)}
    (a : s ⊆ u) (b : t ⊆ v) : read C s t = true → read C u v = true := by
  let step (w : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) :=
    w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
  let Le := fun (w z : List Bool) => ∀ i : ℕ, w.getD i false = true → z.getD i false = true
  have extend (gs : List PEqualNP.CircuitLowerBounds.Gate)
      (ok : ∀ g ∈ gs, g.op = .and ∨ g.op = .or) (w z : List Bool)
      (len : w.length = z.length) (le : Le w z) :
      Le (gs.foldl step w) (gs.foldl step z) := by
    induction gs generalizing w z with
    | nil => exact le
    | cons g gs ih =>
      apply ih (fun k hk => ok k (by simp [hk])) (step w g) (step z g) (by simp [step,len])
      have gate : g.op.eval (g.inputs.map fun i => w.getD i false) = true →
          g.op.eval (g.inputs.map fun i => z.getD i false) = true := by
        rcases ok g (by simp) with hop | hop
        · rw [hop]
          change (g.inputs.map fun i => w.getD i false).all id = true → (g.inputs.map fun i => z.getD i false).all id = true
          simp only [List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
          intro h i hi
          exact le i (h i hi)
        · rw [hop]
          change (g.inputs.map fun i => w.getD i false).any id = true → (g.inputs.map fun i => z.getD i false).any id = true
          simp only [List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
          rintro ⟨i,hi,ha⟩
          exact ⟨i,hi,le i ha⟩
      intro i
      by_cases small : i < w.length
      · simpa only [step,List.getD_append _ _ _ _ small,List.getD_append _ _ _ _ (len ▸ small)] using le i
      · have big : w.length ≤ i := by omega
        simp only [step,List.getD_append_right _ _ _ _ big,List.getD_append_right _ _ _ _ (len ▸ big), ← len]
        cases e : i-w.length with
        | zero => exact gate
        | succ j => simp
  have init : Le (List.ofFn (bits s t)) (List.ofFn (bits u v)) := by
    intro j
    by_cases hj : j < 26
    · rw [List.getD_eq_getElem _ false (by simpa only [List.length_ofFn] using hj),
          List.getD_eq_getElem _ false (by simpa only [List.length_ofFn] using hj)]
      simp only [List.getElem_ofFn]
      have hcast (i : Fin (13+13)) : bits s t i = true → bits u v i = true := by
        refine Fin.addCases (m := 13) (n := 13) ?_ ?_ i
        · intro p
          simpa only [bits, Fin.append_left, decide_eq_true_eq] using a (x := p)
        · intro l
          simpa only [bits, Fin.append_right, decide_eq_true_eq] using b (x := l)
      exact hcast ⟨j,hj⟩
    · rw [List.getD_eq_default _ false (by simp only [List.length_ofFn]; omega)]
      intro h
      exact Bool.noConfusion h
  exact extend C.gates (fun g hg => (hm g hg).1) _ _ (by simp) init C.output

theorem orbit_complete : orbitTest → full := by
  intro test
  obtain ⟨C,hm,hs,hpos,hleft,hright⟩ := R_meta_17405_821 test L_meta_18976
  change ∀ p l, I p l → read C {p} {l} = true at hpos
  change ∀ S : Finset (Fin 13), S.card ≤ 3 → read C S (freeP S) = false at hleft
  change ∀ T : Finset (Fin 13), T.card ≤ 3 → read C (freeL T) T = false at hright
  refine ⟨C,hm,hs,?_⟩
  intro x
  let S : Finset (Fin 13) := Finset.univ.filter (fun p => x (Fin.castAdd 13 p) = true)
  let T : Finset (Fin 13) := Finset.univ.filter (fun l => x (Fin.natAdd 13 l) = true)
  have memP (p : Fin 13) : p ∈ S ↔ x (Fin.castAdd 13 p) = true := by simp [S]
  have memL (l : Fin 13) : l ∈ T ↔ x (Fin.natAdd 13 l) = true := by simp [T]
  have hbits : bits S T = x := by
    funext i
    refine Fin.addCases (m := 13) (n := 13) ?_ ?_ i
    · intro p
      rw [bits, Fin.append_left]
      simp [S]
    · intro l
      rw [bits, Fin.append_right]
      simp [T]
  have here : read C S T = circuitFun 26 C x := by simp [read,hbits]
  rw [← here]
  by_cases e : ∃ p l : Fin 13, I p l ∧ x (Fin.castAdd 13 p) = true ∧ x (Fin.natAdd 13 l) = true
  · have yes : hits x = true := decide_eq_true e
    rw [yes]
    obtain ⟨p,l,i,px,lx⟩ := e
    exact readMono C hm (Finset.singleton_subset_iff.mpr ((memP p).mpr px))
      (Finset.singleton_subset_iff.mpr ((memL l).mpr lx)) (hpos p l i)
  · have no : hits x = false := decide_eq_false e
    rw [no]
    have miss : ∀ p ∈ S, ∀ l ∈ T, ¬ I p l :=
      fun p hp l hl inc => e ⟨p,l,inc,(memP p).mp hp,(memL l).mp hl⟩
    have geo : ∀ p l : Fin 13, (p=l ∨ p=l+1 ∨ p=l+3 ∨ p=l+9) → I p l := by decide +kernel
    rcases L_meta_7259 S T (fun p hp l hl h => miss p hp l hl (geo p l h)) with sp | st
    · have sub : T ⊆ freeP S := fun l hl => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun p hp => miss p hp l hl⟩
      cases z : read C S T with
      | false => rfl
      | true =>
        have c := readMono C hm (Finset.Subset.rfl : S ⊆ S) sub z
        rw [hleft S sp] at c
        contradiction
    · have sub : S ⊆ freeL T := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun l hl => miss p hp l hl⟩
      cases z : read C S T with
      | false => rfl
      | true =>
        have c := readMono C hm sub (Finset.Subset.rfl : T ⊆ T) z
        rw [hright T st] at c
        contradiction

set_option maxRecDepth 100000
set_option maxHeartbeats 0
def sound (seed : ℕ) : Prop := ∀ x4 ∈ [(1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))],           ∀ (x6 : Fin (13 : ℕ)) (x7 : Bool),             have x8 : Fin (13 : ℕ) → Bool := fun (x8 : Fin (13 : ℕ)) => seed.testBit ↑(x4 * x8 + x6);             have x9 : Fin (13 : ℕ) → Bool := fun (x9 : Fin (13 : ℕ)) => seed.testBit (↑(x4 * x9 + x6) + (13 : ℕ));             hits (if x7 = Bool.true then Fin.append (fun (x10 : Fin (13 : ℕ)) => x9 (-x10)) fun (x10 : Fin (13 : ℕ)) => x8 (-x10) else Fin.append x8 x9) = seed.testBit (26 : ℕ)

private lemma sound0 : sound 67117057 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound1 : sound 67239937 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound2 : sound 67100672 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound3 : sound 25018369 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound4 : sound 7962627 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound5 : sound 24444933 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound6 : sound 7405575 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound7 : sound 6815755 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound8 : sound 23330829 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound9 : sound 5799955 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound10 : sound 22282261 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound11 : sound 21757977 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound12 : sound 19988517 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound13 : sound 19415081 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound14 : sound 6619269 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
private lemma sound15 : sound 2179233 := by
  simp only [sound, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel
theorem exact_equivalence : orbitTest ↔ full := by
  refine ⟨orbit_complete,?_⟩
  rintro ⟨C,hm,hs,h⟩
  refine ⟨C,hm,hs,?_⟩
  intro seed hs
  simp only [h]
  change sound seed
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sound0
  · exact sound1
  · exact sound2
  · exact sound3
  · exact sound4
  · exact sound5
  · exact sound6
  · exact sound7
  · exact sound8
  · exact sound9
  · exact sound10
  · exact sound11
  · exact sound12
  · exact sound13
  · exact sound14
  · exact sound15

end PEqualNP.Outside.L_meta_18974_geometry
