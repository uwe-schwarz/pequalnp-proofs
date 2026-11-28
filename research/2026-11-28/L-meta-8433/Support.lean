import Mathlib.Combinatorics.Enumerative.DoubleCounting
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_8433_support
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection

-- The general binary-gate support bound is taken from L-meta-17824.
def scan {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α) : List α :=
  gs.foldl (fun w g => w ++ [step w g]) w

lemma scan_cons {α : Type} (step : List α → Gate → α) (g : Gate) (gs : List Gate) (w : List α) :
    scan step (g :: gs) w = scan step gs (w ++ [step w g]) := rfl

lemma scan_append {α : Type} (step : List α → Gate → α) (gs hs : List Gate) (w : List α) :
    scan step (gs ++ hs) w = scan step hs (scan step gs w) := by
  simp [scan, List.foldl_append]

lemma scan_length {α : Type} (step : List α → Gate → α) (gs : List Gate) (w : List α) :
    (scan step gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [scan_cons, ih]
    simp
    omega

def boolStep (w : List Bool) (g : Gate) : Bool :=
  g.op.eval (g.inputs.map fun i => w.getD i false)

lemma scan_snoc {α : Type} (step : List α → Gate → α) (gs : List Gate) (g : Gate) (w : List α) :
    scan step (gs ++ [g]) w = scan step gs w ++ [step (scan step gs w) g] := by
  rw [scan_append]
  rfl

lemma supports (n : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (F : Finset ℕ) :
    ∃ S : Finset ℕ, S.card ≤ F.card + gs.length ∧
      ∀ (x y : List Bool), x.length = n → y.length = n →
        (∀ i ∈ S, x.getD i false = y.getD i false) →
        ∀ i ∈ F, (scan boolStep gs x).getD i false = (scan boolStep gs y).getD i false := by
  induction gs using List.reverseRecOn generalizing F with
  | nil => exact ⟨F, by simp, fun _ _ _ _ ha => ha⟩
  | append_singleton gs g ih =>
    let j := n + gs.length
    let B := if j ∈ F then F.erase j ∪ g.inputs.toFinset else F
    have hb : B.card ≤ F.card + 1 := by
      by_cases hj : j ∈ F
      · have hu := Finset.card_union_le (F.erase j) g.inputs.toFinset
        have he := Finset.card_erase_add_one hj
        have hd := (List.toFinset_card_le g.inputs).trans (hg g (by simp))
        simp only [B, ite_eq_left hj]
        omega
      · simp [B, hj]
    obtain ⟨S, hS, hs⟩ := ih (fun a ha => hg a (List.mem_append_left _ ha)) B
    refine ⟨S, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
    intro x y hx hy ha i hi
    have ex : (scan boolStep gs x).length = j := by simp [scan_length, hx, j]
    have ey : (scan boolStep gs y).length = j := by simp [scan_length, hy, j]
    rw [scan_snoc, scan_snoc]
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
      apply hs x y hx hy ha i
      by_cases hj : j ∈ F
      · simpa [B, hj] using Finset.mem_union_left g.inputs.toFinset (Finset.mem_erase.mpr ⟨hij.ne, hi⟩)
      · simpa [B, hj] using hi
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      simp only [ex, ey, Nat.sub_self, List.getD_cons_zero]
      unfold boolStep
      congr 1
      apply List.map_congr_left
      intro k hk
      apply hs x y hx hy ha k
      simpa [B, hi] using Finset.mem_union_right (F.erase j) (List.mem_toFinset.mpr hk)
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

lemma essential_bound {n : ℕ} (C : Circuit)
    (hg : ∀ g ∈ C.gates, g.inputs.length ≤ 2)
    (he : ∀ i : Fin n, ∃ x y : Fin n → Bool, (∀ j, j ≠ i → x j = y j) ∧
      circuitFun n C x ≠ circuitFun n C y) :
    n ≤ C.size + 1 := by
  obtain ⟨S, hS, hs⟩ := supports n C.gates hg {C.output}
  suffices hh : Finset.range n ⊆ S by
    have := Finset.card_le_card hh
    simp only [Finset.card_range] at this
    simp only [Finset.card_singleton] at hS
    unfold Circuit.size
    omega
  intro i hi
  by_contra hni
  let a : Fin n := ⟨i, Finset.mem_range.mp hi⟩
  obtain ⟨x, y, hxy, hne⟩ := he a
  apply hne
  show (scan boolStep C.gates (List.ofFn x)).getD C.output false =
    (scan boolStep C.gates (List.ofFn y)).getD C.output false
  apply hs (List.ofFn x) (List.ofFn y) (by simp) (by simp) _ C.output (by simp)
  intro j hj
  by_cases hjn : j < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hjn),
      List.getD_eq_getElem _ _ (by simpa using hjn)]
    simp only [List.getElem_ofFn]
    apply hxy
    intro e
    have he : j = i := congrArg Fin.val e
    exact hni (he ▸ hj)
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hjn),
      List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hjn)]


variable {q N : Nat} {S : Fin N → Finset (Fin N)}

-- Double counting on the pencil is adapted from L-meta-8805.
theorem lines_through_le (hq : 0 < q) (hN : N = q ^ 2 + q + 1)
    (hcard : ∀ l : Fin N, (S l).card = q + 1)
    (huniq : ∀ l m : Fin N, l ≠ m → (S l ∩ S m).card ≤ 1) (p : Fin N) :
    (Finset.univ.filter fun l : Fin N => p ∈ S l).card ≤ q + 1 := by
  have h := Finset.card_mul_le_card_mul (fun (l : Fin N) (p' : Fin N) => p' ∈ S l)
    (s := Finset.univ.filter fun l : Fin N => p ∈ S l) (t := Finset.univ.erase p)
    (m := q) (n := 1) ?_ ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin,
      mul_one] at h
    have e2 : N - 1 = (q + 1) * q := by
      rw [hN, Nat.add_sub_cancel]
      ring
    rw [e2] at h
    exact Nat.le_of_mul_le_mul_right h hq
  · intro l hl
    have e : Finset.bipartiteAbove (fun (l : Fin N) (p' : Fin N) => p' ∈ S l)
        (Finset.univ.erase p) l = (S l).erase p := by
      ext x
      simp only [Finset.bipartiteAbove, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
        and_true]
    rw [e, Finset.card_erase_of_mem (Finset.mem_filter.1 hl).2, hcard l]
    omega
  · intro p' hp'
    apply Finset.card_le_one.2
    intro l1 h1 l2 h2
    simp only [Finset.bipartiteBelow, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    by_contra hne
    have eq := Finset.card_le_one.mp (huniq l1 l2 hne)
      p (Finset.mem_inter.mpr ⟨h1.1,h2.1⟩) p' (Finset.mem_inter.mpr ⟨h1.2,h2.2⟩)
    exact Finset.ne_of_mem_erase hp' eq.symm


theorem pointOnLine (hq : 0 < q) (hN : N = q^2+q+1)
    (hcard : ∀ l : Fin N, (S l).card = q+1)
    (inter : ∀ l m : Fin N, l ≠ m → (S l ∩ S m).card ≤ 1) (p : Fin N) : ∃ l, p ∈ S l := by
  classical
  by_contra! absent
  have h := Finset.card_mul_le_card_mul (fun (l x : Fin N) => x ∈ S l)
    (s := Finset.univ) (t := Finset.univ.erase p) (m := q+1) (n := q+1) ?_ ?_
  · rw [Finset.card_univ,Fintype.card_fin,Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ,Fintype.card_fin] at h
    have hn : N ≤ N-1 := Nat.le_of_mul_le_mul_right h (Nat.succ_pos q)
    omega
  · intro l _
    have eq : Finset.bipartiteAbove (fun (l x : Fin N) => x ∈ S l) (Finset.univ.erase p) l = S l := by
      ext x
      simp only [Finset.bipartiteAbove,Finset.mem_filter,Finset.mem_erase,
        Finset.mem_univ,and_true,and_iff_right_iff_imp]
      exact fun h eq => absent l (eq ▸ h)
    rw [eq,hcard]
  · intro x _
    exact lines_through_le hq hN hcard inter x

private def input (P L : Finset (Fin N)) : Fin (N+N) → Bool :=
  Fin.append (fun i => decide (i ∈ P)) (fun i => decide (i ∈ L))

private theorem evalSets (C : Circuit) (hcomp : ComputesIncidence S C)
    (P L : Finset (Fin N)) : circuitFun (N+N) C (input P L) = incidenceFun S P L := by
  change C.eval (List.ofFn (input P L)) = _
  rw [show List.ofFn (input P L) = incidenceInput P L from List.ofFn_fin_append _ _]
  exact hcomp P L

theorem incidenceSupport (hq : 0 < q) (hN : N = q^2+q+1)
    (hcard : ∀ l : Fin N, (S l).card = q+1)
    (inter : ∀ l m : Fin N, l ≠ m → (S l ∩ S m).card ≤ 1)
    (C : Circuit) (mono : Monotone2 C) (comp : ComputesIncidence S C) : 2*N-1 ≤ C.size := by
  have lower := essential_bound (n := N+N) C (fun g hg => (mono g hg).2) (by
    intro i
    induction i using Fin.addCases with
    | left p =>
      obtain ⟨l,hl⟩ := pointOnLine hq hN hcard inter p
      refine ⟨input {p} {l},input ∅ {l},?_,?_⟩
      · intro j
        induction j using Fin.addCases with
        | left a =>
          intro h
          have ne : a ≠ p := fun eq => h (by rw [eq])
          simp [input,ne]
        | right b => intro _; simp only [input,Fin.append_right]
      · simp [evalSets C comp,incidenceFun,hl]
    | right l =>
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (S l).card by rw [hcard]; omega)
      refine ⟨input {p} {l},input {p} ∅,?_,?_⟩
      · intro j
        induction j using Fin.addCases with
        | left a => simp [input]
        | right b =>
          intro h
          have ne : b ≠ l := fun eq => h (by rw [eq])
          simp only [input,Fin.append_right,Finset.mem_singleton,ne,Finset.notMem_empty]
      · simp [evalSets C comp,incidenceFun,hp])
  omega
end PEqualNP.Outside.L_meta_8433_support
