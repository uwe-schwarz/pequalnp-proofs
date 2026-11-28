import Mathlib
import PEqualNP.Defs
import PEqualNP.Outside.L_meta_4592
import PEqualNP.Outside.L_meta_7007

namespace PEqualNP.Outside.L_meta_8433_aux
open PEqualNP.CircuitLowerBounds PEqualNP.SharedBlockCost PEqualNP.BlindGate

private def run (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun a g => a ++ [g.op.eval (g.inputs.map (fun i => a.getD i false))]) w

private theorem run_prefix (gs : List Gate) (w : List Bool) :
    ∃ t : List Bool, run gs w = w ++ t ∧ t.length = gs.length := by
  induction gs generalizing w with
  | nil => exact ⟨[],by simp [run],rfl⟩
  | cons g gs ih =>
    let b := g.op.eval (g.inputs.map (fun i => w.getD i false))
    obtain ⟨t,ht,hl⟩ := ih (w ++ [b])
    exact ⟨b :: t,by change run gs (w ++ [b]) = _; rw [ht]; simp, by simp [hl]⟩

private theorem inputOr {n : ℕ} (C : Circuit) (i : Fin n) : ComputesOr n C i.val {i} := by
  refine ⟨by have := i.isLt; omega,?_⟩
  intro x
  obtain ⟨t,ht,_⟩ := run_prefix C.gates (List.ofFn x)
  change (run C.gates (List.ofFn x)).getD i.val false = true ↔ _
  rw [ht,List.getD_append _ _ _ _ (by simp)]
  simp

private def addOr (C : Circuit) (u v : ℕ) : Circuit := ⟨C.gates ++ [⟨.or,[u,v]⟩],0⟩

private lemma addOk {n : ℕ} {C : Circuit} (hC : IsOrCircuit n C) {u v : ℕ}
    (hu : u < n+C.gates.length) (hv : v < n+C.gates.length) :
    IsOrCircuit n (addOr C u v) := by
  intro j hj
  change j < (C.gates ++ [_]).length at hj
  change isOrOp ((C.gates ++ [_])[j]).op = true ∧ _
  by_cases hj0 : j < C.gates.length
  · simpa [addOr,List.getElem_append_left hj0] using hC j hj0
  · have ej : j = C.gates.length := by simp at hj; omega
    subst j
    simpa [addOr,isOrOp] using And.intro hu hv

private lemma addWires {n : ℕ} (C : Circuit) (u v : ℕ) (x : Fin n → Bool) :
    (addOr C u v).wires (List.ofFn x) = C.wires (List.ofFn x) ++
      [PEqualNP.BlindGate.wireValue C n x u || PEqualNP.BlindGate.wireValue C n x v] := by
  simp [addOr,Circuit.wires,List.foldl_append,PEqualNP.BlindGate.wireValue,GateOp.eval]

private lemma oldOr {n : ℕ} {C : Circuit} {i : ℕ} {X : Finset (Fin n)} (h : ComputesOr n C i X)
    (u v : ℕ) : ComputesOr n (addOr C u v) i X := by
  refine ⟨by have := h.1; simp [addOr]; omega,?_⟩
  intro x
  have len : (C.wires (List.ofFn x)).length = n + C.gates.length := by
    obtain ⟨t,ht,hl⟩ := run_prefix C.gates (List.ofFn x)
    change (run C.gates (List.ofFn x)).length = _
    rw [ht]; simp [hl]
  rw [PEqualNP.BlindGate.wireValue,addWires,List.getD_append _ _ _ _ (len ▸ h.1)]
  exact h.2 x

private lemma newOr {n : ℕ} {C : Circuit} {u v : ℕ} {X Y : Finset (Fin n)}
    (hu : ComputesOr n C u X) (hv : ComputesOr n C v Y) :
    ComputesOr n (addOr C u v) (n+C.gates.length) (X ∪ Y) := by
  refine ⟨by simp [addOr],?_⟩
  intro x
  obtain ⟨t,ht,hl⟩ := run_prefix C.gates (List.ofFn x)
  have len : (C.wires (List.ofFn x)).length = n + C.gates.length := by
    change (run C.gates (List.ofFn x)).length = _
    rw [ht]; simp [hl]
  rw [PEqualNP.BlindGate.wireValue,addWires,←len]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (le_refl _),
    Nat.sub_self,List.getElem?_cons_zero,Option.getD_some,Bool.or_eq_true,hu.2 x,hv.2 x,
    Finset.mem_union]
  grind

private lemma buildOr {n : ℕ} (C : Circuit) (hC : IsOrCircuit n C) (S : Finset (Fin n))
    (nz : S.Nonempty) : ∃ (D : Circuit) (w : ℕ), IsOrCircuit n D ∧ ComputesOr n D w S ∧
      D.gates.length = C.gates.length + (S.card - 1) ∧
      ∀ i X, ComputesOr n C i X → ComputesOr n D i X := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty nz).elim
  | @insert a S ha ih =>
    rcases S.eq_empty_or_nonempty with rfl | nzS
    · exact ⟨C,a.val,hC,by simpa using inputOr C a,by simp, fun _ _ h => h⟩
    obtain ⟨D,w,hD,hw,hl,keep⟩ := ih nzS
    have hA := inputOr D a
    refine ⟨addOr D a.val w,n+D.gates.length,addOk hD hA.1 hw.1,?_,?_,?_⟩
    · simpa using newOr hA hw
    · have hp := Finset.card_pos.mpr nzS
      simp [addOr,Finset.card_insert_of_notMem ha,hl]; omega
    · exact fun i X h => oldOr (keep i X h) _ _

theorem hasOrCost_flat {n : ℕ} (fam : Finset (Finset (Fin n)))
    (nz : ∀ S ∈ fam, S.Nonempty) : HasOrCost n fam (∑ S ∈ fam, (S.card - 1)) := by
  classical
  induction fam using Finset.induction_on with
  | empty => exact ⟨⟨[],0⟩,⟨by simp [IsOrCircuit],by simp⟩,by simp⟩
  | @insert S fam fresh ih =>
    obtain ⟨C,⟨hC,rep⟩,budget⟩ := ih (fun X hX => nz X (Finset.mem_insert_of_mem hX))
    obtain ⟨D,w,hD,hw,hl,keep⟩ := buildOr C hC S (nz S (Finset.mem_insert_self S fam))
    refine ⟨D,⟨hD,?_⟩,?_⟩
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hX
      · exact ⟨w,hw.1,hw⟩
      · obtain ⟨i,_,hi⟩ := rep X hX
        exact ⟨i,(keep i X hi).1,keep i X hi⟩
    · rw [hl,Finset.sum_insert fresh]; omega
end PEqualNP.Outside.L_meta_8433_aux

namespace PlaneStars8433

abbrev Block (n : Nat) := Fin n × Finset (Fin n)

def weight {n} (L : List (Block n)) : Nat := (L.map fun b => b.2.card).sum

def Covers {n} (lines : Fin n → Finset (Fin n)) (L : List (Block n)) : Prop :=
  (∀ b ∈ L, b.2.Nonempty ∧ b.2 ⊆ lines b.1) ∧
    ∀ r x, x ∈ lines r → ∃ b ∈ L, b.1 = r ∧ x ∈ b.2

private theorem some_large {n} (L : List (Block n)) (h : L.length < weight L) :
    ∃ b ∈ L, 2 ≤ b.2.card := by
  by_contra! h'
  have cap : weight L ≤ L.length := by
    clear h
    induction L with
    | nil => simp [weight]
    | cons b rest ih =>
      have hb := h' b (by simp)
      have hr := ih (fun c hc => h' c (by simp [hc]))
      simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at *
      omega
  omega

theorem split_once {n} {lines : Fin n → Finset (Fin n)} {L : List (Block n)}
    (cov : Covers lines L) (lt : L.length < weight L) :
    ∃ R, Covers lines R ∧ R.length = L.length + 1 ∧ weight R = weight L := by
  obtain ⟨⟨r,S⟩, mem, many⟩ := some_large L lt
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp mem
  have old := cov.1 (r,S) (by simp)
  obtain ⟨p,hp⟩ := old.1
  change p ∈ S at hp
  let right := S.erase p
  have hr : right.Nonempty := by
    apply Finset.card_pos.mp
    have e := Finset.card_erase_add_one hp
    change 2 ≤ S.card at many
    change 0 < (S.erase p).card
    omega
  let R : List (Block n) := a ++ (r,{p}) :: (r,right) :: b
  refine ⟨R, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v hv
    simp only [R, List.mem_append, List.mem_cons] at hv
    rcases hv with hv | h | h | hv
    · exact cov.1 v (by simp [hv])
    · subst v
      exact ⟨by simp, by simpa using old.2 hp⟩
    · subst v
      exact ⟨hr, fun x hx => old.2 (Finset.mem_of_mem_erase hx)⟩
    · exact cov.1 v (by simp [hv])
  · intro l x hx
    obtain ⟨v, hv, eq, hm⟩ := cov.2 l x hx
    simp only [List.mem_append, List.mem_cons] at hv
    rcases hv with hv | h | hv
    · exact ⟨v, by simp [R,hv],eq,hm⟩
    · subst v
      by_cases he : x=p
      · exact ⟨(r,{p}), by simp [R],eq, by simp [he]⟩
      · exact ⟨(r,right), by simp [R],eq, Finset.mem_erase.mpr ⟨he,hm⟩⟩
    · exact ⟨v, by simp [R,hv],eq,hm⟩
  · simp [R, Nat.add_assoc]
  · have hc := Finset.card_erase_add_one hp
    simp [R,right,weight]
    omega

theorem interpolate {n} {lines : Fin n → Finset (Fin n)} (L : List (Block n))
    (cov : Covers lines L) (k : Nat) (lo : L.length ≤ k) (hi : k ≤ weight L) :
    ∃ R, Covers lines R ∧ R.length = k ∧ weight R = weight L := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  induction d with
  | zero => exact ⟨L,cov,by simp,rfl⟩
  | succ d ih =>
    obtain ⟨A,hA,lenA,wtA⟩ := ih (by omega) (by omega)
    obtain ⟨R,hR,lenR,wtR⟩ := split_once hA (by omega)
    exact ⟨R,hR,by omega,by omega⟩


theorem split_plane {n q : Nat} {lines : Fin n → Finset (Fin n)}
    (degrees : ∀ i, (lines i).card = q+1) (k : Nat) (lo : n ≤ k) (hi : k ≤ n*(q+1)) :
    ∃ R, Covers lines R ∧ R.length = k ∧ weight R = n*(q+1) := by
  let L : List (Block n) := List.ofFn fun i => (i, lines i)
  have cov : Covers lines L := by
    constructor
    · intro b hb
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
      exact ⟨Finset.card_pos.mp (by rw [degrees]; omega), Finset.Subset.rfl⟩
    · intro r x hx
      exact ⟨(r,lines r), List.mem_ofFn.mpr ⟨r,rfl⟩,rfl,hx⟩
  have len : L.length = n := by simp [L]
  have wt : weight L = n*(q+1) := by
    simp only [weight,L,List.map_ofFn,Function.comp_def,degrees,List.ofFn_const]
    simp
  obtain ⟨R,hR,sz,wr⟩ := interpolate L cov k (by omega) (by omega)
  exact ⟨R,hR,sz,wr.trans wt⟩

theorem familyCost_bound {n : Nat} {α : Type} [DecidableEq α] (f : Block n → α)
    (cost : α → Nat) (L : List (Block n)) :
    ∑ b ∈ (L.map f).toFinset, cost b ≤ (L.map (cost ∘ f)).sum := by
  induction L with
  | nil => simp
  | cons b rest ih =>
    by_cases h : f b ∈ (rest.map f).toFinset
    · simp only [List.map_cons,List.toFinset_cons,Finset.insert_eq_of_mem h,List.sum_cons]
      exact le_trans ih (Nat.le_add_left _ _)
    · simp only [List.map_cons,List.toFinset_cons,Finset.sum_insert h,List.sum_cons,Function.comp_apply]
      omega

theorem leaves_minus_blocks {n} (L : List (Block n)) (h : ∀ b ∈ L, b.2.Nonempty) :
    (L.map (fun b => b.2.card-1)).sum + L.length = weight L := by
  induction L with
  | nil => simp [weight]
  | cons b rest ih =>
    have hb := Finset.card_pos.mpr (h b (by simp))
    have hr := ih (fun c hc => h c (by simp [hc]))
    simp only [weight,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

end PlaneStars8433

namespace PlaneStars8433

open PEqualNP.SharedBlockCost

theorem family_image {α β : Type} [DecidableEq β] (L : List α) (f : α → β) :
    Finset.image (fun i : Fin L.length => f (L.get i)) Finset.univ = (L.map f).toFinset := by
  ext v
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,L.get_mem i,rfl⟩)
  · intro h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hw
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg f hi⟩

theorem family_of_budget {q n s c : Nat} (lines : Fin n → Finset (Fin n))
    (degrees : ∀ i, (lines i).card = q+1) (small : n ≤ s+c)
    (budget : n*(q+1) ≤ 3*s+95*c) :
    ∃ (k a b : Nat) (P T : Fin k → Finset (Fin n)),
      k ≤ s+c ∧ a+b ≤ 2*s+94*c ∧ HasOrCost n (Finset.image P Finset.univ) a ∧
      HasOrCost n (Finset.image T Finset.univ) b ∧
      ∀ l p, p ∈ lines l → ∃ i, p ∈ P i ∧ l ∈ T i ∧
        (((2 ≤ (T i).card ∨ (P i).card ≤ 1) ∧ ∀ j ∈ T i, p ∈ lines j) ∨
         ((2 ≤ (P i).card ∨ (T i).card ≤ 1) ∧ ∀ j ∈ P i, j ∈ lines l)) := by
  let k := min (s+c) (n*(q+1))
  have low : n ≤ k := by
    have h : n ≤ n*(q+1) := by rw [Nat.mul_succ]; omega
    exact le_min small h
  obtain ⟨R, cov, len, wt⟩ := split_plane degrees k low (min_le_right _ _)
  let P (i : Fin R.length) := (R.get i).2
  let T (i : Fin R.length) : Finset (Fin n) := {(R.get i).1}
  let F := Finset.image P Finset.univ
  let G := Finset.image T Finset.univ
  let a := ∑ X ∈ F, (X.card-1)
  have hP : HasOrCost n F a := PEqualNP.Outside.L_meta_8433_aux.hasOrCost_flat F (by
    intro X h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (cov.1 _ (R.get_mem i)).1)
  have hT : HasOrCost n G 0 := by
    have h := PEqualNP.Outside.L_meta_8433_aux.hasOrCost_flat G (by
      intro X h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Finset.singleton_nonempty _)
    have z : (∑ X ∈ G, (X.card-1)) = 0 := by
      apply Finset.sum_eq_zero
      intro X hx; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      simp [T]
    rwa [z] at h
  have upper : a ≤ (R.map (fun b => b.2.card-1)).sum := by
    simpa only [a,F,P,family_image,Function.comp_def] using
      (familyCost_bound (n:=n) Prod.snd (fun X : Finset (Fin n) => X.card-1) R)
  have eq := leaves_minus_blocks R (fun b h => (cov.1 b h).1)
  have cost : a ≤ 2*s+94*c := by
    dsimp [k] at len
    omega
  refine ⟨R.length,a,0,P,T,len ▸ min_le_left _ _,by simpa using cost,hP,hT,?_⟩
  intro l p hp
  obtain ⟨B,hB,hl,hr⟩ := cov.2 l p hp
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hB
  have eqL : (R.get i).1 = l := hi ▸ hl
  have memP : p ∈ P i := by
    change p ∈ (R.get i).2
    rw [hi]
    exact hr
  refine ⟨i,memP,Finset.mem_singleton.mpr eqL.symm,Or.inr ⟨Or.inr (by simp [T]),?_⟩⟩
  intro j h
  rw [←eqL]
  exact (cov.1 _ (R.get_mem i)).2 h

end PlaneStars8433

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

namespace PEqualNP.Outside.L_meta_8433_zero
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.CrossAnd PEqualNP.GenericRejection

-- The incidence accounting adapts R-meta-2664-1. Uniqueness uses only the pairwise intersection bound.
theorem noCrossBound {N q : Nat} (S : Fin N → Finset (Fin N)) (C : Circuit)
    (hn : 0 < N) (degree : ∀ l, (S l).card=q+1)
    (thin : ∀ l m : Fin N, l≠m → (S l ∩ S m).card ≤ 1)
    (mono : Monotone2 C) (comp : ComputesIncidence S C)
    (zero : crossCount (N+N) (Finset.univ.map (Fin.natAddEmb N)) C = 0) :
    N*(q+1) ≤ 2*C.size := by
  classical
  -- Two named points determine at most one line, and two named lines meet in at most one point.
  let lineOf (a b : Fin N) :=
    if e : ∃ l, a ∈ S l ∧ b ∈ S l then e.choose else a
  let pointOf (a b : Fin N) :=
    if e : ∃ p, p ∈ S a ∧ p ∈ S b then e.choose else a
  have joinHit {a b l : Fin N} (ab : a≠b) (ha : a ∈ S l) (hb : b ∈ S l) : lineOf a b = l := by
    have e : ∃ l, a ∈ S l ∧ b ∈ S l := ⟨l,ha,hb⟩
    rw [show lineOf a b = e.choose from dite_eq_left e]
    by_contra ne
    exact ab (Finset.card_le_one.mp (thin e.choose l ne)
      a (Finset.mem_inter.mpr ⟨e.choose_spec.1,ha⟩)
      b (Finset.mem_inter.mpr ⟨e.choose_spec.2,hb⟩))
  have meetHit {a b p : Fin N} (ab : a≠b) (ha : p ∈ S a) (hb : p ∈ S b) : pointOf a b = p := by
    have e : ∃ p, p ∈ S a ∧ p ∈ S b := ⟨p,ha,hb⟩
    rw [show pointOf a b = e.choose from dite_eq_left e]
    exact Finset.card_le_one.mp (thin a b ab) _ (Finset.mem_inter.mpr e.choose_spec)
      _ (Finset.mem_inter.mpr ⟨ha,hb⟩)

  obtain ⟨a,b,t,cover⟩ := PEqualNP.Outside.L_meta_4592 N S C hn mono comp zero
  let charge (g : Fin C.size) : Finset (Fin N × Fin N) :=
    if t g=0 then {(a g,b g)} else if t g=1 then
      {(a g,lineOf (a g) (b g)), (b g,lineOf (a g) (b g))}
    else {(pointOf (a g) (b g),a g), (pointOf (a g) (b g),b g)}
  have cap (g : Fin C.size) : (charge g).card ≤ 2 := by
    dsimp only [charge]
    split
    · simp
    · split <;> exact Finset.card_le_two
  have locate (p l : Fin N) (hit : p ∈ S l) : ∃ g, (p,l) ∈ charge g := by
    obtain ⟨g,h | h | h⟩ := cover p l hit
    · obtain ⟨code,rfl,rfl⟩ := h
      exact ⟨g,by simp [charge,code]⟩
    · obtain ⟨code,ab,which,h1,h2⟩ := h
      have line := joinHit ab h1 h2
      rcases which with rfl | rfl <;> exact ⟨g,by simp [charge,code,line]⟩
    · obtain ⟨code,ab,which,h1,h2⟩ := h
      have point := meetHit ab h1 h2
      rcases which with rfl | rfl <;> exact ⟨g,by simp [charge,code,point]⟩
  let fiber (l : Fin N) := (S l) ×ˢ ({l} : Finset (Fin N))
  have disj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint fiber := by
    intro l _ m _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨p,k⟩ h1 h2
    have a : k=l := Finset.mem_singleton.mp (Finset.mem_product.mp h1).2
    have b : k=m := Finset.mem_singleton.mp (Finset.mem_product.mp h2).2
    exact ne (a.symm.trans b)
  have coversAll : Finset.univ.biUnion fiber ⊆ Finset.univ.biUnion charge := by
    rintro ⟨p,l⟩ h
    obtain ⟨m,_,hm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hpt,hs⟩ := Finset.mem_product.mp hm
    obtain rfl := Finset.mem_singleton.mp hs
    obtain ⟨g,hg⟩ := locate p l hpt
    exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,hg⟩
  calc
    N*(q+1) = (Finset.univ.biUnion fiber).card := by
      rw [Finset.card_biUnion disj]
      simp only [fiber,Finset.card_product,Finset.card_singleton,Nat.mul_one,degree,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    _ ≤ _ := Finset.card_le_card coversAll
    _ ≤ ∑ g : Fin C.size, (charge g).card := Finset.card_biUnion_le
    _ ≤ ∑ _g : Fin C.size, 2 := Finset.sum_le_sum (fun g _ => cap g)
    _ = 2*C.size := by simp [Nat.mul_comm]
end PEqualNP.Outside.L_meta_8433_zero

namespace PlaneStars8433

theorem from_numeric : (∀ (x1 x2 : ℕ) (x3 : Fin x2 → Finset (Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),   (199 : ℕ) ≤ x1 →     x2 = x1 ^ (2 : ℕ) + x1 + (1 : ℕ) →       (∀ (x7 : Fin x2), (x3 x7).card = x1 + (1 : ℕ)) →         (∀ (x8 x9 : Fin x2), x8 ≠ x9 → (x3 x8 ∩ x3 x9).card ≤ (1 : ℕ)) →           PEqualNP.MetaComplexity.Monotone2 x4 →             PEqualNP.GenericRejection.ComputesIncidence x3 x4 →               have x11 : ℕ := PEqualNP.CrossAnd.crossCount (x2 + x2) (Finset.map (Fin.natAddEmb x2) Finset.univ) x4;               x2 * (x1 + 1) ≤ 3 * x4.size + 95 * x11 → ∃ (x12 : ℕ) (x13 : ℕ) (x14 : ℕ) (x15 : Fin x12 → Finset (Fin x2)) (x16 : Fin x12 → Finset (Fin x2)), x12 ≤ x4.size + x11 ∧ x13 + x14 ≤ (2 : ℕ) * x4.size + (94 : ℕ) * x11 ∧ PEqualNP.SharedBlockCost.HasOrCost x2 (Finset.image x15 Finset.univ) x13 ∧ PEqualNP.SharedBlockCost.HasOrCost x2 (Finset.image x16 Finset.univ) x14 ∧ ∀ (x17 x18 : Fin x2), x18 ∈ x3 x17 → ∃ (x20 : Fin x12), x18 ∈ x15 x20 ∧ x17 ∈ x16 x20 ∧ ((((2 : ℕ) ≤ (x16 x20).card ∨ (x15 x20).card ≤ (1 : ℕ)) ∧ ∀ x21 ∈ x16 x20, x18 ∈ x3 x21) ∨ ((2 : ℕ) ≤ (x15 x20).card ∨ (x16 x20).card ≤ (1 : ℕ)) ∧ ∀ x21 ∈ x15 x20, x21 ∈ x3 x17)) := by
  intro q n lines C hq hn deg inter mono comp c h
  have support := PEqualNP.Outside.L_meta_8433_support.incidenceSupport (by omega : 0 < q) hn deg inter C mono comp
  apply PlaneStars8433.family_of_budget lines deg _ h
  omega

theorem when_zero : (∀ (x1 x2 : ℕ) (x3 : Fin x2 → Finset (Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),   (199 : ℕ) ≤ x1 →     x2 = x1 ^ (2 : ℕ) + x1 + (1 : ℕ) →       (∀ (x7 : Fin x2), (x3 x7).card = x1 + (1 : ℕ)) →         (∀ (x8 x9 : Fin x2), x8 ≠ x9 → (x3 x8 ∩ x3 x9).card ≤ (1 : ℕ)) →           PEqualNP.MetaComplexity.Monotone2 x4 →             PEqualNP.GenericRejection.ComputesIncidence x3 x4 →               have x11 : ℕ := PEqualNP.CrossAnd.crossCount (x2 + x2) (Finset.map (Fin.natAddEmb x2) Finset.univ) x4;               x11 = 0 → ∃ (x12 : ℕ) (x13 : ℕ) (x14 : ℕ) (x15 : Fin x12 → Finset (Fin x2)) (x16 : Fin x12 → Finset (Fin x2)), x12 ≤ x4.size + x11 ∧ x13 + x14 ≤ (2 : ℕ) * x4.size + (94 : ℕ) * x11 ∧ PEqualNP.SharedBlockCost.HasOrCost x2 (Finset.image x15 Finset.univ) x13 ∧ PEqualNP.SharedBlockCost.HasOrCost x2 (Finset.image x16 Finset.univ) x14 ∧ ∀ (x17 x18 : Fin x2), x18 ∈ x3 x17 → ∃ (x20 : Fin x12), x18 ∈ x15 x20 ∧ x17 ∈ x16 x20 ∧ ((((2 : ℕ) ≤ (x16 x20).card ∨ (x15 x20).card ≤ (1 : ℕ)) ∧ ∀ x21 ∈ x16 x20, x18 ∈ x3 x21) ∨ ((2 : ℕ) ≤ (x15 x20).card ∨ (x16 x20).card ≤ (1 : ℕ)) ∧ ∀ x21 ∈ x15 x20, x21 ∈ x3 x17)) := by
  intro q n lines C hq hn degrees thin mono comp c hzero
  apply from_numeric q n lines C hq hn degrees thin mono comp
  have hpos : 0 < n := by rw [hn]; omega
  have bound := PEqualNP.Outside.L_meta_8433_zero.noCrossBound lines C hpos degrees thin mono comp hzero
  omega

end PlaneStars8433

namespace PlaneStars8433

variable {α β : Type} [DecidableEq α] [DecidableEq β]

def remainder (E : Finset (α × β)) (P : Finset α) (L : Finset β) : Finset (α × β) :=
  E.filter fun e => e.1 ∉ P ∧ e.2 ∉ L

theorem incidence_loss (d : Nat) (E : Finset (α × β)) (P : Finset α) (L : Finset β)
    (degP : ∀ p ∈ P, (E.filter fun e => e.1 = p).card ≤ d)
    (degL : ∀ l ∈ L, (E.filter fun e => e.2 = l).card ≤ d) :
    E.card ≤ (remainder E P L).card + (P.card+L.card)*d := by
  classical
  let A := P.biUnion fun p => E.filter fun e => e.1=p
  let B := L.biUnion fun l => E.filter fun e => e.2=l
  have cover : E ⊆ remainder E P L ∪ A ∪ B := by
    intro e he
    by_cases hp : e.1 ∈ P
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e.1,hp,Finset.mem_filter.mpr ⟨he,rfl⟩⟩))
    by_cases hl : e.2 ∈ L
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨e.2,hl,Finset.mem_filter.mpr ⟨he,rfl⟩⟩)
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hp,hl⟩))
  have left : A.card ≤ P.card*d := by
    calc
      A.card ≤ ∑ p ∈ P, (E.filter fun e => e.1=p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, d := Finset.sum_le_sum degP
      _ = _ := by simp
  have right : B.card ≤ L.card*d := by
    calc
      B.card ≤ ∑ l ∈ L, (E.filter fun e => e.2=l).card := Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ L, d := Finset.sum_le_sum degL
      _ = _ := by simp
  rw [Nat.add_mul]
  have hu := Finset.card_le_card cover
  have h1 := Finset.card_union_le (remainder E P L) A
  have h2 := Finset.card_union_le (remainder E P L ∪ A) B
  omega

theorem accumulated_loss {σ : Type} (edges cross : σ → Nat) (bound drop : Nat)
    (base : ∀ x, cross x = 0 → edges x ≤ bound)
    (step : ∀ x, 0 < cross x → ∃ y, cross y < cross x ∧ edges x ≤ edges y+drop)
    (x : σ) : edges x ≤ bound+cross x*drop := by
  generalize e : cross x = k
  induction k using Nat.strong_induction_on generalizing x with
  | ind k ih =>
    by_cases hk : k=0
    · have hc0 : cross x = 0 := e.trans hk
      simpa [hk] using base x hc0
    · obtain ⟨y,hy,le⟩ := step x (by omega)
      have sub := ih (cross y) (by omega) y rfl
      have mult := Nat.mul_le_mul_right drop (show cross y+1 ≤ k by omega)
      rw [Nat.add_mul,Nat.one_mul] at mult
      omega

-- Each restriction may introduce its own two constant gates.
theorem small_cross_threshold (q n s c : Nat) (hn : n=q^2+q+1)
    (few : 6*c ≤ q) (bound : n*(q+1) ≤ 2*(s+2*c) + c*(2*(q+1)^2)) :
    n*(q+1) ≤ 3*s+6*c := by
  have identity : n*(q+1) = q*(q+1)^2 + (q+1) := by rw [hn]; ring
  have cap := Nat.mul_le_mul_right ((q+1)^2) few
  have move : 6*c*(q+1)^2 = 3*(c*(2*(q+1)^2)) := by ring
  rw [move] at cap
  omega


def meets (E : Finset (α × β)) (X : Finset α) (Y : Finset β) : Prop :=
  ∃ e ∈ E, e.1 ∈ X ∧ e.2 ∈ Y

def aroundPoints (E : Finset (α × β)) (A : Finset α) : Finset β :=
  A.biUnion fun p => (E.filter fun e => e.1 = p).image Prod.snd

def aroundLines (E : Finset (α × β)) (B : Finset β) : Finset α :=
  B.biUnion fun l => (E.filter fun e => e.2 = l).image Prod.fst

theorem pin_semantics (E : Finset (α × β)) (A X : Finset α) (B Y : Finset β)
    (independent : ¬meets E A B) :
    meets E (A ∪ (X \ aroundLines E B)) (B ∪ (Y \ aroundPoints E A)) ↔
    meets (remainder E (aroundLines E B) (aroundPoints E A)) X Y := by
  have neP (e) (he : e ∈ E) (hA : e.1 ∈ A) : e.2 ∈ aroundPoints E A :=
    Finset.mem_biUnion.mpr ⟨_,hA,Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,rfl⟩,rfl⟩⟩
  have neL (e) (he : e ∈ E) (hB : e.2 ∈ B) : e.1 ∈ aroundLines E B :=
    Finset.mem_biUnion.mpr ⟨_,hB,Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,rfl⟩,rfl⟩⟩
  constructor
  · rintro ⟨e,he,hp,hl⟩
    rcases Finset.mem_union.mp hp with ha|hp
    · rcases Finset.mem_union.mp hl with hb|hl
      · exact False.elim (independent ⟨e,he,ha,hb⟩)
      · exact False.elim ((Finset.mem_sdiff.mp hl).2 (neP _ he ha))
    · rcases Finset.mem_union.mp hl with hb|hl
      · exact False.elim ((Finset.mem_sdiff.mp hp).2 (neL _ he hb))
      obtain ⟨hx,hnx⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hy,hny⟩ := Finset.mem_sdiff.mp hl
      exact ⟨e,Finset.mem_filter.mpr ⟨he,hnx,hny⟩,hx,hy⟩
  · rintro ⟨e,he,hx,hy⟩
    obtain ⟨he,hnx,hny⟩ := Finset.mem_filter.mp he
    exact ⟨e,he,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hnx⟩),
      Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy,hny⟩)⟩

theorem pin_loss (E : Finset (α × β)) (A : Finset α) (B : Finset β) (d : Nat)
    (szA : A.card ≤ 1) (szB : B.card ≤ 1)
    (degP : ∀ p, (E.filter fun e => e.1=p).card ≤ d)
    (degL : ∀ l, (E.filter fun e => e.2=l).card ≤ d) :
    E.card ≤ (remainder E (aroundLines E B) (aroundPoints E A)).card+2*d^2 := by
  have left : (aroundLines E B).card ≤ d := calc
    _ ≤ ∑ l ∈ B, ((E.filter fun e => e.2=l).image Prod.fst).card := Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ B, d := Finset.sum_le_sum (fun l _ => le_trans Finset.card_image_le (degL l))
    _ = B.card*d := by simp
    _ ≤ d := by simpa using Nat.mul_le_mul_right d szB
  have right : (aroundPoints E A).card ≤ d := calc
    _ ≤ ∑ p ∈ A, ((E.filter fun e => e.1=p).image Prod.snd).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ A, d := Finset.sum_le_sum (fun p _ => le_trans Finset.card_image_le (degP p))
    _ = A.card*d := by simp
    _ ≤ d := by simpa using Nat.mul_le_mul_right d szA
  have h := incidence_loss d E (aroundLines E B) (aroundPoints E A) (fun p _ => degP p) (fun l _ => degL l)
  have cap := Nat.mul_le_mul_right d (Nat.add_le_add left right)
  have eq : (d+d)*d=2*d^2 := by ring
  omega

end PlaneStars8433

namespace PlaneStars8433
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.CrossAnd PEqualNP.GenericRejection

-- The incidence accounting adapts R-meta-2664-1. Uniqueness uses only the pairwise intersection bound.
def edgesOf {N : Nat} (S : Fin N → Finset (Fin N)) : Finset (Fin N × Fin N) :=
  Finset.univ.biUnion fun l => (S l) ×ˢ ({l} : Finset (Fin N))

@[simp] theorem edge_mem {N : Nat} (S : Fin N → Finset (Fin N)) (p l : Fin N) :
    (p,l) ∈ edgesOf S ↔ p ∈ S l := by simp [edgesOf]

theorem noCrossEdges {N : Nat} (S : Fin N → Finset (Fin N)) (C : Circuit)
    (hn : 0 < N)
    (thin : ∀ l m : Fin N, l≠m → (S l ∩ S m).card ≤ 1)
    (mono : Monotone2 C) (comp : ComputesIncidence S C)
    (zero : crossCount (N+N) (Finset.univ.map (Fin.natAddEmb N)) C = 0) :
    (edgesOf S).card ≤ 2*C.size := by
  classical
  -- Two named points determine at most one line, and two named lines meet in at most one point.
  let lineOf (a b : Fin N) :=
    if e : ∃ l, a ∈ S l ∧ b ∈ S l then e.choose else a
  let pointOf (a b : Fin N) :=
    if e : ∃ p, p ∈ S a ∧ p ∈ S b then e.choose else a
  have joinHit {a b l : Fin N} (ab : a≠b) (ha : a ∈ S l) (hb : b ∈ S l) : lineOf a b = l := by
    have e : ∃ l, a ∈ S l ∧ b ∈ S l := ⟨l,ha,hb⟩
    rw [show lineOf a b = e.choose from dite_eq_left e]
    by_contra ne
    exact ab (Finset.card_le_one.mp (thin e.choose l ne)
      a (Finset.mem_inter.mpr ⟨e.choose_spec.1,ha⟩)
      b (Finset.mem_inter.mpr ⟨e.choose_spec.2,hb⟩))
  have meetHit {a b p : Fin N} (ab : a≠b) (ha : p ∈ S a) (hb : p ∈ S b) : pointOf a b = p := by
    have e : ∃ p, p ∈ S a ∧ p ∈ S b := ⟨p,ha,hb⟩
    rw [show pointOf a b = e.choose from dite_eq_left e]
    exact Finset.card_le_one.mp (thin a b ab) _ (Finset.mem_inter.mpr e.choose_spec)
      _ (Finset.mem_inter.mpr ⟨ha,hb⟩)

  obtain ⟨a,b,t,cover⟩ := PEqualNP.Outside.L_meta_4592 N S C hn mono comp zero
  let charge (g : Fin C.size) : Finset (Fin N × Fin N) :=
    if t g=0 then {(a g,b g)} else if t g=1 then
      {(a g,lineOf (a g) (b g)), (b g,lineOf (a g) (b g))}
    else {(pointOf (a g) (b g),a g), (pointOf (a g) (b g),b g)}
  have cap (g : Fin C.size) : (charge g).card ≤ 2 := by
    dsimp only [charge]
    split
    · simp
    · split <;> exact Finset.card_le_two
  have locate (p l : Fin N) (hit : p ∈ S l) : ∃ g, (p,l) ∈ charge g := by
    obtain ⟨g,h | h | h⟩ := cover p l hit
    · obtain ⟨code,rfl,rfl⟩ := h
      exact ⟨g,by simp [charge,code]⟩
    · obtain ⟨code,ab,which,h1,h2⟩ := h
      have line := joinHit ab h1 h2
      rcases which with rfl | rfl <;> exact ⟨g,by simp [charge,code,line]⟩
    · obtain ⟨code,ab,which,h1,h2⟩ := h
      have point := meetHit ab h1 h2
      rcases which with rfl | rfl <;> exact ⟨g,by simp [charge,code,point]⟩
  let fiber (l : Fin N) := (S l) ×ˢ ({l} : Finset (Fin N))
  have disj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint fiber := by
    intro l _ m _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨p,k⟩ h1 h2
    have a : k=l := Finset.mem_singleton.mp (Finset.mem_product.mp h1).2
    have b : k=m := Finset.mem_singleton.mp (Finset.mem_product.mp h2).2
    exact ne (a.symm.trans b)
  have coversAll : Finset.univ.biUnion fiber ⊆ Finset.univ.biUnion charge := by
    rintro ⟨p,l⟩ h
    obtain ⟨m,_,hm⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hpt,hs⟩ := Finset.mem_product.mp hm
    obtain rfl := Finset.mem_singleton.mp hs
    obtain ⟨g,hg⟩ := locate p l hpt
    exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,hg⟩
  calc
    (edgesOf S).card = (Finset.univ.biUnion fiber).card := rfl
    _ ≤ _ := Finset.card_le_card coversAll
    _ ≤ ∑ g : Fin C.size, (charge g).card := Finset.card_biUnion_le
    _ ≤ ∑ _g : Fin C.size, 2 := Finset.sum_le_sum (fun g _ => cap g)
    _ = 2*C.size := by simp [Nat.mul_comm]
end PlaneStars8433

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

namespace PlaneStars8433
open PEqualNP.Outside.L_meta_8433_pinning

variable {n : Nat}

@[simp] theorem mem_aroundPoints (S : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (l : Fin n) :
    l ∈ aroundPoints (edgesOf S) A ↔ ∃ p ∈ A, p ∈ S l := by
  constructor
  · intro h
    obtain ⟨p,hp,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨a,b⟩,he,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he,rfl⟩ := Finset.mem_filter.mp he
    exact ⟨a,hp,(edge_mem S a b).mp (Finset.mem_filter.mp he).1⟩
  · rintro ⟨p,hp,hl⟩
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨(p,l),
      Finset.mem_filter.mpr ⟨(edge_mem S p l).mpr hl,rfl⟩,rfl⟩⟩

@[simp] theorem mem_aroundLines (S : Fin n → Finset (Fin n)) (A : Finset (Fin n)) (p : Fin n) :
    p ∈ aroundLines (edgesOf S) A ↔ ∃ l ∈ A, p ∈ S l := by
  constructor
  · intro h
    obtain ⟨l,hl,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨a,b⟩,he,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he,rfl⟩ := Finset.mem_filter.mp he
    exact ⟨b,hl,(edge_mem S a b).mp (Finset.mem_filter.mp he).1⟩
  · rintro ⟨l,hl,hp⟩
    exact Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_image.mpr ⟨(p,l),
      Finset.mem_filter.mpr ⟨(edge_mem S p l).mpr hp,rfl⟩,rfl⟩⟩

theorem residual_edges (S : Fin n → Finset (Fin n)) (P L : Finset (Fin n)) :
    edgesOf (PEqualNP.Outside.L_meta_8433_pinning.residual S P L) = remainder (edgesOf S) (aroundLines (edgesOf S) L) (aroundPoints (edgesOf S) P) := by
  ext ⟨p,l⟩
  simp only [edge_mem,remainder,Finset.mem_filter,mem_aroundPoints,mem_aroundLines]
  simp only [PEqualNP.Outside.L_meta_8433_pinning.residual,availableLines,availablePoints,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.disjoint_left]
  split <;> simp_all <;> grind

theorem point_slice (S : Fin n → Finset (Fin n)) (p : Fin n) :
    ((edgesOf S).filter fun e => e.1=p) =
      ({p} : Finset (Fin n)) ×ˢ (Finset.univ.filter fun l => p ∈ S l) := by
  ext ⟨u,l⟩; simp; grind

theorem line_slice (S : Fin n → Finset (Fin n)) (l : Fin n) :
    ((edgesOf S).filter fun e => e.2=l) = S l ×ˢ ({l} : Finset (Fin n)) := by
  ext ⟨u,m⟩; simp; grind

theorem residual_sub (S : Fin n → Finset (Fin n)) (P L : Finset (Fin n)) (l : Fin n) :
    PEqualNP.Outside.L_meta_8433_pinning.residual S P L l ⊆ S l := by
  unfold PEqualNP.Outside.L_meta_8433_pinning.residual
  split
  · exact Finset.inter_subset_left
  · exact Finset.empty_subset _

theorem residual_loss (S : Fin n → Finset (Fin n)) (P L : Finset (Fin n)) (d : Nat)
    (pc : P.card ≤ 1) (lc : L.card ≤ 1)
    (pd : ∀ p, (Finset.univ.filter fun l => p ∈ S l).card ≤ d)
    (ld : ∀ l, (S l).card ≤ d) :
    (edgesOf S).card ≤ (edgesOf (PEqualNP.Outside.L_meta_8433_pinning.residual S P L)).card+2*d^2 := by
  rw [residual_edges]
  apply pin_loss _ _ _ d pc lc
  · intro p; simpa [point_slice,Finset.card_product] using pd p
  · intro l; simpa [line_slice,Finset.card_product] using ld l

end PlaneStars8433

namespace MixedPricing

variable {P L : Type*}

/-- Evaluation of a union of point-line products with atomic relation `R`. -/
def Hits (R : P → L → Prop) (X : Set P) (Y : Set L) : Prop :=
  ∃ p ∈ X, ∃ l ∈ Y, R p l

/-- Test two term witnesses together. Four endpoints suffice for global soundness. -/
theorem sound_iff_four_corners (A B E : P → L → Prop) :
    (∀ X Y, Hits A X Y → Hits B X Y → Hits E X Y) ↔
    ∀ u v p l, A u v → B p l → E u v ∨ E u l ∨ E p v ∨ E p l := by
  classical
  constructor
  · intro h u v p l ha hb
    obtain ⟨w, hw, t, ht, he⟩ := h {u,p} {v,l}
      ⟨u, by simp, v, by simp, ha⟩ ⟨p, by simp, l, by simp, hb⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ht
    rcases hw with rfl | rfl <;> rcases ht with rfl | rfl <;> tauto
  · rintro h X Y ⟨u,hu,v,hv,ha⟩ ⟨p,hp,l,hl,hb⟩
    rcases h u v p l ha hb with h | h | h | h
    · exact ⟨u,hu,v,hv,h⟩
    · exact ⟨u,hu,l,hl,h⟩
    · exact ⟨p,hp,v,hv,h⟩
    · exact ⟨p,hp,l,hl,h⟩

/-- Outside the two witness neighborhoods the other operand can safely replace the AND. -/
theorem mask_sound {A B E : P → L → Prop}
    (sound : ∀ X Y, Hits A X Y → Hits B X Y → Hits E X Y)
    {u v} (ha : A u v) (bad : ¬ E u v) (X : Set P) (Y : Set L)
    (hx : ∀ p ∈ X, ¬ E p v) (hy : ∀ l ∈ Y, ¬ E u l) : Hits B X Y → Hits E X Y := by
  rintro ⟨p,hp,l,hl,hb⟩
  have h := (sound_iff_four_corners A B E).1 sound u v p l ha hb
  exact ⟨p,hp,l,hl,h.resolve_left bad |>.resolve_left (hy l hl) |>.resolve_left (hx p hp)⟩

/-- Hardwiring the negative witness on while its neighbors are off preserves incidence. -/
theorem force_witness {E : P → L → Prop} {u v} (bad : ¬ E u v) (X : Set P) (Y : Set L)
    (hx : ∀ p ∈ X, ¬ E p v) (hy : ∀ l ∈ Y, ¬ E u l) :
    Hits E (insert u X) (insert v Y) ↔ Hits E X Y := by
  constructor
  · rintro ⟨p,hp,l,hl,h⟩
    rcases hp with rfl | hp <;> rcases hl with rfl | hl
    · exact (bad h).elim
    · exact (hy _ hl h).elim
    · exact (hx _ hp h).elim
    · exact ⟨_,hp,_,hl,h⟩
  · rintro ⟨p,hp,l,hl,h⟩
    exact ⟨p,Or.inr hp,l,Or.inr hl,h⟩

/-- The official line axioms imply the point degree bound needed for the star repairs. -/
theorem point_degree {N q : ℕ} (hq : 0 < q) (order : N = q^2+q+1)
    (S : Fin N → Finset (Fin N)) (degree : ∀ l, (S l).card = q+1)
    (thin : ∀ l m, l ≠ m → (S l ∩ S m).card ≤ 1) (u : Fin N) :
    (Finset.univ.filter (fun l => u ∈ S l)).card ≤ q+1 := by
  classical
  let T := Finset.univ.filter (fun l => u ∈ S l)
  have member {l} (hl : l ∈ T) : u ∈ S l := (Finset.mem_filter.mp hl).2
  have disj : (T : Set (Fin N)).PairwiseDisjoint (fun l => (S l).erase u) := by
    intro l hl m hm ne
    apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    have hp := Finset.mem_erase.mp hp1
    exact hp.1 (Finset.card_le_one.mp (thin l m ne) p
      (Finset.mem_inter.mpr ⟨hp.2,(Finset.mem_erase.mp hp2).2⟩) u
      (Finset.mem_inter.mpr ⟨member hl,member hm⟩))
  have sub : T.biUnion (fun l => (S l).erase u) ⊆ Finset.univ.erase u := by
    intro p hp
    obtain ⟨l,_,h⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1, Finset.mem_univ _⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_biUnion disj] at count
  have cv : (∑ l ∈ T, ((S l).erase u).card) = T.card * q := by
    calc
      _ = ∑ _l ∈ T, q := Finset.sum_congr rfl (fun l hl => by
        rw [Finset.card_erase_of_mem (member hl),degree]; omega)
      _ = _ := by simp
  rw [cv, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at count
  have nminus : N - 1 = q^2 + q := by omega
  rw [nminus] at count
  change T.card ≤ q+1
  apply Nat.le_of_mul_le_mul_right _ hq
  nlinarith

/-- Arithmetic for the repair using one extra zero gate and at most `2*(q+1)` stars. -/
theorem pricing {q N s : ℕ} (hq : 199 ≤ q) (order : N = q^2+q+1)
    (bound : N*(q+1) ≤ 2*(s+1+2*(q+1)*(q+2))) :
    s+1+2*(q+1)*(q+2) ≤ s+s/2 ∧ N*(q+1) ≤ 3*s := by
  have h : 6*(1+2*(q+1)*(q+2)) ≤ N*(q+1) := by
    rw [order]
    nlinarith [Nat.mul_le_mul_right ((q+1)^2) hq]
  omega

end MixedPricing

namespace PlaneStars8433
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.CrossAnd PEqualNP.GenericRejection

abbrev crosses (n : Nat) (C : Circuit) :=
  crossCount (n+n) (Finset.univ.map (Fin.natAddEmb n)) C

def DegreeBound {n : Nat} (S : Fin n → Finset (Fin n)) (d : Nat) :=
  (∀ l, (S l).card ≤ d) ∧ (∀ p, (Finset.univ.filter fun l => p ∈ S l).card ≤ d)

def Thin {n : Nat} (S : Fin n → Finset (Fin n)) :=
  ∀ l m, l≠m → (S l ∩ S m).card ≤ 1

theorem sub_degree {n d : Nat} {S T : Fin n → Finset (Fin n)}
    (le : ∀ l, T l ⊆ S l) (deg : DegreeBound S d) : DegreeBound T d := by
  refine ⟨fun l => (Finset.card_le_card (le l)).trans (deg.1 l),?_⟩
  intro p
  apply le_trans _ (deg.2 p)
  apply Finset.card_le_card
  intro l h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le l (Finset.mem_filter.mp h).2⟩

theorem sub_thin {n : Nat} {S T : Fin n → Finset (Fin n)}
    (le : ∀ l, T l ⊆ S l) (thin : Thin S) : Thin T := by
  intro l m ne
  exact (Finset.card_le_card (Finset.inter_subset_inter (le l) (le m))).trans (thin l m ne)

def ReductionStep (n : Nat) :=
  ∀ (S : Fin n → Finset (Fin n)) (C : Circuit),
    Monotone2 C → ComputesIncidence S C → 0 < crosses n C →
    ∃ (T : Fin n → Finset (Fin n)) (D : Circuit),
      Monotone2 D ∧ ComputesIncidence T D ∧ D.size ≤ C.size+2 ∧ crosses n D < crosses n C ∧
      (T=S ∨ ∃ P L : Finset (Fin n), P.card ≤ 1 ∧ L.card ≤ 1 ∧
        T=PEqualNP.Outside.L_meta_8433_pinning.residual S P L)

theorem pinning_bound {n : Nat} (hn : 0<n) (d : Nat) (step : ReductionStep n)
    (S : Fin n → Finset (Fin n)) (C : Circuit) (deg : DegreeBound S d) (thin : Thin S)
    (mono : Monotone2 C) (comp : ComputesIncidence S C) :
    (edgesOf S).card ≤ 2*C.size + crosses n C*(2*d^2+4) := by
  generalize h : crosses n C = k
  induction k using Nat.strong_induction_on generalizing S C with
  | ind k ih =>
    by_cases zero : k=0
    · have z := noCrossEdges S C hn thin mono comp (h.trans zero)
      simpa [zero] using z
    · obtain ⟨T,D,dm,dc,ds,dd,why⟩ := step S C mono comp (by omega)
      have retain : (∀ l, T l ⊆ S l) ∧ (edgesOf S).card ≤ (edgesOf T).card+2*d^2 := by
        rcases why with rfl|⟨P,L,pc,lc,rfl⟩
        · exact ⟨fun _ => Finset.Subset.rfl, Nat.le_add_right _ _⟩
        · exact ⟨residual_sub S P L, residual_loss S P L d pc lc deg.2 deg.1⟩
      have sub := ih (crosses n D) (by omega) T D (sub_degree retain.1 deg)
        (sub_thin retain.1 thin) dm dc rfl
      have mult := Nat.mul_le_mul_right (2*d^2+4) (show crosses n D+1≤k by omega)
      rw [Nat.add_mul,Nat.one_mul] at mult
      omega

theorem edges_count {n q : Nat} (S : Fin n → Finset (Fin n))
    (degree : ∀ l,(S l).card=q+1) : (edgesOf S).card = n*(q+1) := by
  unfold edgesOf
  rw [Finset.card_biUnion]
  · simp [degree]
  · intro i _ j _ h
    apply Finset.disjoint_left.mpr
    rintro ⟨p,l⟩ h1 h2
    have hi : l=i := Finset.mem_singleton.mp (Finset.mem_product.mp h1).2
    have hj : l=j := Finset.mem_singleton.mp (Finset.mem_product.mp h2).2
    exact h (hi.symm.trans hj)

theorem condition_small_cross {n q : Nat} (hn : n=q^2+q+1) (hq : 199 ≤ q)
    (step : ReductionStep n) (S : Fin n → Finset (Fin n)) (C : Circuit)
    (degree : ∀ l,(S l).card=q+1) (thin : Thin S)
    (mono : Monotone2 C) (comp : ComputesIncidence S C) (few : 6*crosses n C ≤ q) :
    n*(q+1) ≤ 3*C.size+6*crosses n C := by
  have deg : DegreeBound S (q+1) := ⟨fun l => (degree l).le,
    MixedPricing.point_degree (by omega) hn S degree thin⟩
  have bound := pinning_bound (show 0<n by rw [hn]; omega) _ step S C deg thin mono comp
  rw [edges_count S degree] at bound
  apply small_cross_threshold q n C.size (crosses n C) hn few
  calc
    _ ≤ _ := bound
    _ = _ := by ring

end PlaneStars8433

namespace PlaneStars8433.PhysicalPin
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.SyntacticMultilinear
open PEqualNP.MetaComplexity.NestedCover PEqualNP.CrossAnd

def route {n : Nat} (pins : Fin n → Option Bool) (w : Nat) : Nat :=
  if h : w < n then
    match pins ⟨w,h⟩ with
    | none => w
    | some true => n
    | some false => n+1
  else w+2

def rewire {n} (pins : Fin n → Option Bool) (g : Gate) : Gate :=
  ⟨g.op,g.inputs.map (route pins)⟩

def physical {n} (pins : Fin n → Option Bool) (C : Circuit) : Circuit :=
  ⟨⟨.and,[]⟩ :: ⟨.or,[]⟩ :: C.gates.map (rewire pins), route pins C.output⟩

theorem size_physical {n} (pins : Fin n → Option Bool) (C : Circuit) :
    (physical pins C).size = C.size+2 := by simp [physical,Circuit.size]

theorem mono_physical {n} (pins : Fin n → Option Bool) {C : Circuit} (h : Monotone2 C) :
    Monotone2 (physical pins C) := by
  intro g hg
  simp only [physical,List.mem_cons,List.mem_map] at hg
  rcases hg with e | e | ⟨a,ha,rfl⟩
  · subst g; exact ⟨Or.inl rfl,by decide⟩
  · subst g; exact ⟨Or.inr rfl,by decide⟩
  · obtain ⟨op,ar⟩ := h a ha
    exact ⟨op,by simpa [rewire] using ar⟩

private theorem route_lt {n k w} (pins : Fin n → Option Bool) (hk : n ≤ k) (hw : w<k) :
    route pins w < k+2 := by
  by_cases hn : w<n
  · simp only [route,dite_eq_left hn]
    cases e : pins ⟨w,hn⟩ with
    | none => simp; omega
    | some b => cases b <;> simp <;> omega
  · simp [route,hn]; omega

private def Aligned {α} {n} (pins : Fin n → Option Bool) (d : α) (R : α → α → Prop)
    (old new : List α) : Prop :=
  n ≤ old.length ∧ new.length = old.length+2 ∧ ∀ w, R (new.getD (route pins w) d) (old.getD w d)

private theorem aligned_push {α n} {pins : Fin n → Option Bool} {d : α} {R : α → α → Prop}
    {old new : List α} (h : Aligned pins d R old new) (defaultOK : R d d)
    {a b : α} (ok : R b a) : Aligned pins d R (old++[a]) (new++[b]) := by
  obtain ⟨hn,len,matchRead⟩ := h
  refine ⟨by simp;omega,by simp;omega,?_⟩
  intro w
  rcases lt_trichotomy w old.length with lower|eq|higher
  · have target : route pins w < new.length := len ▸ route_lt pins hn lower
    rw [List.getD_append _ _ _ _ target,List.getD_append _ _ _ _ lower]
    exact matchRead w
  · subst w
    have routeNext : route pins old.length = new.length := by simp [route,show ¬ old.length<n by omega,len]
    rw [routeNext,List.getD_append_right _ _ _ _ (le_refl _),List.getD_append_right _ _ _ _ (le_refl _)]
    simpa using ok
  · have hn' : ¬ w<n := by omega
    have oo : (old++[a]).length ≤ w := by simp;omega
    have nn : (new++[b]).length ≤ route pins w := by simp [route,hn'];omega
    rw [List.getD_eq_default _ _ nn,List.getD_eq_default _ _ oo]
    exact defaultOK

private theorem atRaw {α} {n} (x : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn x).getD i.val d = x i := by
  simp [List.getD_eq_getElem?_getD,i.isLt]

private theorem aligned_inputs {α n} (pins : Fin n → Option Bool) (d t f : α)
    (old new : Fin n → α) (R : α → α → Prop) (dd : R d d)
    (pointwise : ∀ i, R (match pins i with | none => new i | some true => t | some false => f) (old i)) :
    Aligned pins d R (List.ofFn old) (List.ofFn new ++ [t,f]) := by
  refine ⟨by simp,by simp,?_⟩
  intro w
  by_cases hn : w<n
  · let i : Fin n := ⟨w,hn⟩
    change R ((List.ofFn new ++ [t,f]).getD (route pins i.val) d) ((List.ofFn old).getD i.val d)
    rw [atRaw]
    have hyp := pointwise i
    simp only [route,dite_eq_left i.isLt,Fin.eta] 
    cases eq : pins i with
    | none =>
      rw [List.getD_append _ _ _ _ (by simp [i,hn]),atRaw]
      simpa [eq] using hyp
    | some b =>
      cases b
      · rw [List.getD_append_right _ _ _ _ (by simp)]
        simpa [eq] using hyp
      · rw [List.getD_append_right _ _ _ _ (by simp)]
        simpa [eq] using hyp
  · rw [List.getD_eq_default _ _ (show (List.ofFn new ++ [t,f]).length ≤ route pins w by simp [route,hn];omega)]
    rw [List.getD_eq_default _ _ (show (List.ofFn old).length ≤ w by simp;omega)]
    exact dd

def evalStep (ws : List Bool) (g : Gate) :=
  ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]

private theorem eval_pass {n} (pins : Fin n → Option Bool) (gs : List Gate) (old new : List Bool)
    (h : Aligned pins false Eq old new) :
    Aligned pins false Eq (gs.foldl evalStep old) ((gs.map (rewire pins)).foldl evalStep new) := by
  induction gs generalizing old new with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.map_cons,List.foldl_cons]
    apply ih
    apply aligned_push h rfl
    have same : ((rewire pins g).inputs.map fun i => new.getD i false) =
        g.inputs.map fun i => old.getD i false := by
      simp only [rewire,List.map_map]
      apply List.map_congr_left
      intro i _; exact h.2.2 i
    exact congrArg g.op.eval same

theorem eval_physical {n} (pins : Fin n → Option Bool) (C : Circuit) (x : Fin n → Bool) :
    (physical pins C).eval (List.ofFn x) = C.eval (List.ofFn fun i => (pins i).getD (x i)) := by
  have base := aligned_inputs pins false true false (fun i => (pins i).getD (x i)) x Eq rfl (by
    intro i;cases h : pins i with
    | none => rfl
    | some b => cases b <;> rfl)
  have out := (eval_pass pins C.gates _ _ base).2.2 C.output
  change (((C.gates.map (rewire pins)).foldl evalStep ((List.ofFn x ++ [true]) ++ [false])).getD
      (route pins C.output) false) =
      (C.gates.foldl evalStep (List.ofFn fun i => (pins i).getD (x i))).getD C.output false
  rw [List.append_assoc]
  exact out


private theorem support_pass {n} (pins : Fin n → Option Bool) (gs : List Gate)
    (old new : List (Finset (Fin n))) (h : Aligned pins ∅ (· ⊆ ·) old new) :
    Aligned pins ∅ (· ⊆ ·) (gs.foldl supportStep old) ((gs.map (rewire pins)).foldl supportStep new) := by
  induction gs generalizing old new with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.map_cons,List.foldl_cons]
    apply ih
    apply aligned_push h (Finset.Subset.rfl)
    change ((g.inputs.map (route pins)).foldr (fun w acc => new.getD w ∅ ∪ acc) ∅) ⊆
      (g.inputs.foldr (fun w acc => old.getD w ∅ ∪ acc) ∅)
    generalize g.inputs = wires
    induction wires with
    | nil => exact Finset.Subset.rfl
    | cons w xs induction => exact Finset.union_subset_union (h.2.2 w) induction

theorem support_physical {n} (pins : Fin n → Option Bool) (C : Circuit) (w : Nat) :
    support n (physical pins C) (route pins w) ⊆ support n C w := by
  let single := fun i : Fin n => ({i} : Finset (Fin n))
  have base := aligned_inputs pins ∅ ∅ ∅ single single (· ⊆ ·) Finset.Subset.rfl (by
    intro i
    cases h : pins i with
    | none => exact Finset.Subset.rfl
    | some b => cases b <;> exact Finset.empty_subset _)
  have out := (support_pass pins C.gates _ _ base).2.2 w
  change (((C.gates.map (rewire pins)).foldl supportStep ((List.ofFn single ++ [∅]) ++ [∅])).getD
      (route pins w) ∅) ⊆ _
  rw [List.append_assoc]
  exact out

theorem operand_physical {n} (pins : Fin n → Option Bool) (C : Circuit) (j w : Nat) :
    operandSupport n (physical pins C) (j+2) (route pins w) ⊆ operandSupport n C j w := by
  by_cases earlier : w < n+j
  · have next : route pins w < n+(j+2) := by
      simpa only [Nat.add_assoc] using route_lt pins (Nat.le_add_right n j) earlier
    simpa [operandSupport,earlier,next] using support_physical pins C w
  · have raw : ¬ w<n := by omega
    have next : ¬ route pins w < n+(j+2) := by simp [route,raw];omega
    simp [operandSupport,earlier,next]

private theorem rewire_at {n} (pins : Fin n → Option Bool) (C : Circuit) (j : Nat)
    (hj : j < C.gates.length) :
    gateAt (physical pins C) (j+2) = rewire pins (gateAt C j) := by
  simp [gateAt,physical,List.getD_eq_getElem?_getD,hj]

private theorem old_cross {n} (pins : Fin n → Option Bool) (M : Finset (Fin n))
    (C : Circuit) (j : Nat) (hj : j<C.gates.length) (h : IsCrossAnd n M (physical pins C) (j+2)) :
    IsCrossAnd n M C j := by
  unfold IsCrossAnd at *
  rw [rewire_at pins C j hj] at h
  obtain ⟨op,length,bad⟩ := h
  have len : (gateAt C j).inputs.length = 2 := by simpa [rewire] using length
  obtain ⟨u,v,uv⟩ := List.length_eq_two.mp len
  refine ⟨op,len,?_⟩
  simp only [rewire,uv,List.map_cons,List.map_nil,List.getD_cons_zero,List.getD_cons_succ] at bad ⊢
  obtain s | s := bad
  · exact Or.inl ⟨s.1.mono (Finset.inter_subset_inter_right (operand_physical pins C j u)),
      s.2.mono (Finset.inter_subset_inter_right (operand_physical pins C j v))⟩
  · exact Or.inr ⟨s.1.mono (Finset.sdiff_subset_sdiff (operand_physical pins C j u) Finset.Subset.rfl),
      s.2.mono (Finset.sdiff_subset_sdiff (operand_physical pins C j v) Finset.Subset.rfl)⟩

private theorem cross_index_ge {n} {pins : Fin n → Option Bool} {M : Finset (Fin n)}
    {C : Circuit} {j : Nat} (h : IsCrossAnd n M (physical pins C) j) : 2 ≤ j := by
  by_contra! less
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl | rfl <;> simp [IsCrossAnd,gateAt,physical,List.getD_eq_getElem?_getD] at h

theorem cross_physical {n} (pins : Fin n → Option Bool) (M : Finset (Fin n)) (C : Circuit) :
    crossCount n M (physical pins C) ≤ crossCount n M C := by
  unfold crossCount
  apply Finset.card_le_card_of_injOn (fun j => j-2)
  · intro j hj
    obtain ⟨range,cross⟩ := Finset.mem_filter.mp hj
    have low := cross_index_ge cross
    have high := Finset.mem_range.mp range
    simp only [physical,List.length_cons,List.length_map] at high
    have j0 : j-2<C.gates.length := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j0,old_cross pins M C (j-2) j0 (by simpa [Nat.sub_add_cancel low] using cross)⟩
  · intro i hi j hj eq
    obtain ⟨_,ci⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,cj⟩ := Finset.mem_filter.mp hj
    have li := cross_index_ge ci
    have lj := cross_index_ge cj
    change i-2 = j-2 at eq
    omega

end PlaneStars8433.PhysicalPin

namespace PlaneStars8433
open PEqualNP.CircuitLowerBounds PEqualNP.GenericRejection
open PEqualNP.Outside.L_meta_8433_pinning
open PhysicalPin

variable {n : Nat}

def bits (X Y : Finset (Fin n)) : Fin (n+n) → Bool :=
  Fin.append (fun p => decide (p ∈ X)) (fun l => decide (l ∈ Y))

theorem bits_eq (X Y : Finset (Fin n)) : List.ofFn (bits X Y) = incidenceInput X Y :=
  List.ofFn_fin_append _ _

def sidePins (A free : Finset (Fin n)) (i : Fin n) : Option Bool :=
  if i ∈ A then some true else if i ∈ free then none else some false

def inputPins (S : Fin n → Finset (Fin n)) (P L : Finset (Fin n)) : Fin (n+n) → Option Bool :=
  Fin.append (sidePins P (availablePoints S P L)) (sidePins L (availableLines S P L))

private theorem side_value (A free X : Finset (Fin n)) (i : Fin n) :
    (sidePins A free i).getD (decide (i ∈ X)) = decide (i ∈ A ∪ (X ∩ free)) := by
  by_cases a : i ∈ A <;> by_cases f : i ∈ free <;> simp [sidePins,a,f]

theorem physical_on_sets (S : Fin n → Finset (Fin n)) (P L X Y : Finset (Fin n)) (C : Circuit) :
    (physical (inputPins S P L) C).eval (incidenceInput X Y) =
    C.eval (incidenceInput (P ∪ X ∩ availablePoints S P L) (L ∪ Y ∩ availableLines S P L)) := by
  rw [←bits_eq,eval_physical,←bits_eq]
  apply congrArg C.eval
  apply congrArg List.ofFn
  funext i
  induction i using Fin.addCases with
  | left a =>
    simp only [bits,inputPins,Fin.append_left]
    exact side_value _ _ _ _
  | right b =>
    simp only [bits,inputPins,Fin.append_right]
    exact side_value _ _ _ _

theorem physically_pinned_computes (S : Fin n → Finset (Fin n)) (P L : Finset (Fin n))
    (C D : Circuit) (comp : ComputesIncidence S C) (neg : IsFalseInput S P L)
    (same : ∀ X Y, P ⊆ X → L ⊆ Y → D.eval (incidenceInput X Y) = C.eval (incidenceInput X Y)) :
    ComputesIncidence (PEqualNP.Outside.L_meta_8433_pinning.residual S P L) (physical (inputPins S P L) D) := by
  intro X Y
  rw [physical_on_sets,same _ _ Finset.subset_union_left Finset.subset_union_left,comp,pinIncidence _ _ _ _ _ neg]

end PlaneStars8433

namespace PEqualNP.Outside.L_meta_8433_bypass
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.CrossAnd PEqualNP.SyntacticMultilinear PEqualNP.GenericRejection
open PEqualNP.Outside.L_meta_4592

def bypass (C : Circuit) (j : Fin C.size) (keep : Nat) : Circuit :=
  ⟨C.gates.set j ⟨.or,[keep]⟩, C.output⟩

@[simp] theorem size_bypass (C : Circuit) (j : Fin C.size) (keep : Nat) :
    (bypass C j keep).size = C.size := by simp [bypass,Circuit.size]

theorem mono_bypass {C : Circuit} (j : Fin C.size) (keep : Nat) (h : Monotone2 C) :
    Monotone2 (bypass C j keep) := by
  intro g hg
  rcases List.mem_or_eq_of_mem_set hg with old | rfl
  · exact h g old
  · exact ⟨by simp, by simp⟩

-- Both executions share the complete prefix and use the same suffix.
private theorem splitRun {α : Type} (f : α → Gate → α) (C : Circuit) (j : Fin C.size)
    (g : Gate) (start : α) :
    let P := (C.gates.take j).foldl f start
    let tail := C.gates.drop (j+1)
    C.gates.foldl f start = tail.foldl f (f P C.gates[j.val]) ∧
    (C.gates.set j g).foldl f start = tail.foldl f (f P g) := by
  let gates := C.gates
  have hj : j.val < C.gates.length := j.isLt
  constructor
  · conv_lhs => rw [←List.take_append_drop j.val C.gates,List.drop_eq_getElem_cons hj,
      List.foldl_append,List.foldl_cons]
  · have hs : j.val < (C.gates.set j g).length := by simpa using hj
    conv_lhs => rw [←List.take_append_drop j.val (C.gates.set j g),List.drop_eq_getElem_cons hs,
      List.foldl_append,List.foldl_cons]
    simp [List.take_set_of_le (le_refl _), List.drop_set_of_lt (Nat.lt_succ_self _)]

theorem support_bypass {n : Nat} (C : Circuit) (j : Fin C.size) {keep : Nat}
    (mem : keep ∈ C.gates[j.val].inputs) :
    support n (bypass C j keep) (n+j.val) ⊆ support n C (n+j.val) := by
  let init := List.ofFn (fun i : Fin n => ({i} : Finset (Fin n)))
  let P := (C.gates.take j).foldl supportStep init
  have hj : j.val < C.gates.length := j.isLt
  have len : P.length = n+j.val := by
    simp [P,init,L_meta_7007.fold_len,List.length_take,Nat.min_eq_left hj.le]
  obtain ⟨old,new⟩ := splitRun supportStep C j ⟨.or,[keep]⟩ init
  change (((C.gates.set j ⟨.or,[keep]⟩).foldl supportStep init).getD (n+j.val) ∅) ⊆
    ((C.gates.foldl supportStep init).getD (n+j.val) ∅)
  rw [old,new]
  rw [L_meta_7007.fold_getD _ _ _ (by change n+j.val < (supportStep P _).length; rw [L_meta_7007.supportStep_length,len]; omega),
    L_meta_7007.fold_getD _ _ _ (by change n+j.val < (supportStep P _).length; rw [L_meta_7007.supportStep_length,len]; omega)]
  change (supportStep P ⟨.or,[keep]⟩).getD (n+j.val) ∅ ⊆ (supportStep P C.gates[j.val]).getD (n+j.val) ∅
  rw [←len]
  simp only [supportStep,List.getD_eq_getElem?_getD,List.getElem?_concat_length,
    Option.getD_some,List.foldr_cons,List.foldr_nil,Finset.union_empty]
  intro i hi
  exact (mem_foldr_union _ _ _).mpr ⟨keep,mem,hi⟩

theorem cross_bypass {n : Nat} (M : Finset (Fin n)) (C : Circuit) (j : Fin C.size) {keep : Nat}
    (mem : keep ∈ C.gates[j.val].inputs) (cross : IsCrossAnd n M C j.val) :
    crossCount n M (bypass C j keep) < crossCount n M C :=
  PEqualNP.Outside.L_meta_7007 n M C j [keep] cross (support_bypass C j mem)

def readBefore (C : Circuit) (j : Fin C.size) (x : List Bool) (u : Nat) :=
  (run (C.gates.take j) x).getD u false

theorem readBefore_eq (C : Circuit) (j : Fin C.size) {x : List Bool} {u : Nat}
    (valid : u < x.length+j.val) : readBefore C j x u = (C.wires x).getD u false := by
  have hj : j.val < C.gates.length := j.isLt
  change _ = (run C.gates x).getD u false
  conv_rhs => rw [←List.take_append_drop j.val C.gates,run_append,run_getD _ _ _ (by
    rw [run_length,List.length_take,Nat.min_eq_left hj.le]; exact valid)]
  rfl

def AndPair (C : Circuit) (j : Fin C.size) (keep drop : Nat) : Prop :=
  C.gates[j.val].op = .and ∧ (C.gates[j.val].inputs = [keep,drop] ∨ C.gates[j.val].inputs = [drop,keep])

private theorem pairRun (C : Circuit) (j : Fin C.size) {keep drop : Nat}
    (pair : AndPair C j keep drop) (x : List Bool) :
    let P := run (C.gates.take j) x
    let a := readBefore C j x keep
    let b := readBefore C j x drop
    let tail := C.gates.drop (j+1)
    C.wires x = run tail (P ++ [a && b]) ∧
      (bypass C j keep).wires x = run tail (P ++ [a]) := by
  obtain ⟨op,args⟩ := pair
  obtain ⟨old,new⟩ := splitRun step C j ⟨.or,[keep]⟩ x
  constructor
  · change C.gates.foldl step x = _
    rw [old]
    change run _ (step (run _ x) C.gates[j.val]) = _
    congr 1
    rcases args with arg | arg <;> simp [step,op,arg,GateOp.eval,readBefore,Bool.and_comm]
  · change (C.gates.set j ⟨.or,[keep]⟩).foldl step x = _
    rw [new]
    change run _ (step (run _ x) ⟨.or,[keep]⟩) = _
    simp [step,GateOp.eval,readBefore]

theorem wires_grow {C : Circuit} (mono : Monotone2 C) (j : Fin C.size)
    {keep drop : Nat} (pair : AndPair C j keep drop) (x : List Bool) (w : Nat) :
    (C.wires x).getD w false = true → ((bypass C j keep).wires x).getD w false = true := by
  obtain ⟨old,new⟩ := pairRun C j pair x
  rw [old,new]
  apply run_mono _ (fun g hg => mono g (List.mem_of_mem_drop hg)) (by simp) _ w
  intro i hi
  let P := run (C.gates.take j) x
  by_cases h : i < P.length
  · rw [List.getD_append _ _ _ _ h] at hi ⊢
    exact hi
  · have le := Nat.le_of_not_lt h
    rw [List.getD_append_right _ _ _ _ le] at hi ⊢
    cases diff : i-P.length with
    | zero =>
      have ab : (readBefore C j x keep && readBefore C j x drop) = true := by simpa [diff] using hi
      simp only [Bool.and_eq_true] at ab
      exact ab.1
    | succ k => simp [diff] at hi

theorem wires_eq_if {C : Circuit} (j : Fin C.size) {keep drop : Nat} (pair : AndPair C j keep drop)
    (x : List Bool) (h : readBefore C j x keep = false ∨ readBefore C j x drop = true) :
    (bypass C j keep).wires x = C.wires x := by
  obtain ⟨old,new⟩ := pairRun C j pair x
  rw [old,new]
  rcases h with h | h <;> simp [h]

theorem eval_grow {C : Circuit} (mono : Monotone2 C) (j : Fin C.size)
    {keep drop : Nat} (pair : AndPair C j keep drop) (x : List Bool) :
    C.eval x = true → (bypass C j keep).eval x = true :=
  wires_grow mono j pair x C.output

theorem eval_eq_if {C : Circuit} (j : Fin C.size) {keep drop : Nat} (pair : AndPair C j keep drop)
    (x : List Bool) (h : readBefore C j x keep = false ∨ readBefore C j x drop = true) :
    (bypass C j keep).eval x = C.eval x := by
  change ((bypass C j keep).wires x).getD C.output false = _
  rw [wires_eq_if j pair x h]
  rfl

-- The pinned input may be any assignment on which the operand being discarded is true.
theorem eval_pinned {C : Circuit} (j : Fin C.size) {keep drop : Nat} (pair : AndPair C j keep drop)
    {x : List Bool} (valid : drop < x.length+j.val) (fires : (C.wires x).getD drop false = true) :
    (bypass C j keep).eval x = C.eval x :=
  eval_eq_if j pair x (Or.inr ((readBefore_eq C j valid).trans fires))

-- Soundness of the retained operand on negative assignments alone suffices.
theorem computes_if_sound {n : Nat} {S : Fin n → Finset (Fin n)} {C : Circuit}
    (mono : Monotone2 C) (comp : ComputesIncidence S C) (j : Fin C.size)
    {keep drop : Nat} (pair : AndPair C j keep drop) (valid : keep < n+n+j.val)
    (sound : ∀ X Y, wval n C keep X Y = true → incidenceFun S X Y = true) :
    ComputesIncidence S (bypass C j keep) := by
  intro X Y
  cases h : incidenceFun S X Y with
  | true => exact eval_grow mono j pair _ ((comp X Y).trans h)
  | false =>
    have quiet : wval n C keep X Y = false := Bool.eq_false_iff.mpr (fun t => by
      have := (sound X Y t).symm.trans h; contradiction)
    have len : keep < (incidenceInput X Y).length + j.val := by
      rwa [incidenceInput_length]
    rw [eval_eq_if j pair _ (Or.inl ((readBefore_eq C j len).trans quiet)),comp X Y,h]
theorem AndPair.keep_mem {C : Circuit} {j : Fin C.size} {a b : Nat} (pair : AndPair C j a b) :
    a ∈ C.gates[j.val].inputs := by
  rcases pair.2 with e | e <;> simp [e]

theorem AndPair.swap {C : Circuit} {j : Fin C.size} {a b : Nat} (pair : AndPair C j a b) :
    AndPair C j b a := ⟨pair.1,pair.2.symm⟩

theorem operands_of_cross {n : Nat} (M : Finset (Fin n)) (C : Circuit) (j : Fin C.size)
    (cross : IsCrossAnd n M C j.val) :
    ∃ a b, AndPair C j a b ∧ a < n+j.val ∧ b < n+j.val := by
  have hj : j.val < C.gates.length := j.isLt
  have gate : gateAt C j.val = C.gates[j.val]'hj := by simp [gateAt,List.getD,hj]
  obtain ⟨op,len,hit⟩ := cross
  obtain ⟨a,b,args⟩ := List.length_eq_two.mp len
  refine ⟨a,b,⟨gate ▸ op,Or.inl (gate ▸ args)⟩,?_⟩
  simp only [args,List.getD_cons_zero,List.getD_cons_succ] at hit
  have valid (w) (h : (operandSupport n C j.val w).Nonempty) : w < n+j.val := by
    by_contra! le
    simp [operandSupport,Nat.not_lt_of_le le] at h
  rcases hit with ⟨⟨pa,ha⟩,⟨pb,hb⟩⟩ | ⟨⟨pa,ha⟩,⟨pb,hb⟩⟩
  · exact ⟨valid _ ⟨pa,(Finset.mem_inter.mp ha).1⟩,valid _ ⟨pb,(Finset.mem_inter.mp hb).1⟩⟩
  · exact ⟨valid _ ⟨pa,(Finset.mem_sdiff.mp ha).1⟩,valid _ ⟨pb,(Finset.mem_sdiff.mp hb).1⟩⟩

theorem eval_incidence_pinned {n : Nat} {C : Circuit} (j : Fin C.size) {keep drop : Nat}
    (pair : AndPair C j keep drop) (valid : drop < n+n+j.val) {X Y : Finset (Fin n)}
    (fires : wval n C drop X Y = true) :
    (bypass C j keep).eval (incidenceInput X Y) = C.eval (incidenceInput X Y) := by
  apply eval_pinned j pair _ fires
  rwa [incidenceInput_length]

end PEqualNP.Outside.L_meta_8433_bypass

namespace PlaneStars8433
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection PEqualNP.CrossAnd
open PEqualNP.Outside.L_meta_4592 PEqualNP.Outside.L_meta_8433_bypass
open PEqualNP.Outside.L_meta_8433_pinning PhysicalPin

theorem oneStep {n : Nat} (S : Fin n → Finset (Fin n)) (C : Circuit)
    (mono : Monotone2 C) (comp : ComputesIncidence S C) (pos : 0 < crossCount (n+n) (lines n) C) :
    ∃ (T : Fin n → Finset (Fin n)) (D : Circuit), Monotone2 D ∧ ComputesIncidence T D ∧
      D.size ≤ C.size+2 ∧ crossCount (n+n) (lines n) D < crossCount (n+n) (lines n) C ∧
      (T = S ∨ ∃ P L : Finset (Fin n), P.card ≤ 1 ∧ L.card ≤ 1 ∧ IsFalseInput S P L ∧
        T = residual S P L) := by
  classical
  let marked := (Finset.range C.gates.length).filter (IsCrossAnd (n+n) (lines n) C)
  have nonempty : marked.Nonempty := Finset.card_pos.mp pos
  let cut := marked.min' nonempty
  have member : cut ∈ marked := Finset.min'_mem marked nonempty
  obtain ⟨range,cross⟩ := Finset.mem_filter.mp member
  have inRange := Finset.mem_range.mp range
  let j : Fin C.size := ⟨cut,inRange⟩
  have first : ∀ i < j.val, ¬ IsCrossAnd (n+n) (lines n) C i := by
    intro i hi crossed
    have mem : i ∈ marked := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi.trans inRange),crossed⟩
    exact (Nat.not_le_of_gt hi) (Finset.min'_le marked i mem)
  obtain ⟨a,b,pair,va,vb⟩ := operands_of_cross (lines n) C j cross
  by_cases sound : ∀ X Y, wval n C a X Y = true → incidenceFun S X Y = true
  · exact ⟨S,bypass C j a,mono_bypass j a mono,computes_if_sound mono comp j pair va sound,
        by simp,cross_bypass (lines n) C j pair.keep_mem cross,Or.inl rfl⟩
  push Not at sound
  obtain ⟨X,Y,fires,bad⟩ := sound
  have neg : IsFalseInput S X Y := by
    intro l hl
    apply Finset.disjoint_left.mpr
    intro p hp hx
    exact bad (decide_eq_true ⟨p,hx,l,hl,hp⟩)
  obtain ⟨P,_,L,_,pc,lc,independent,stays⟩ := negativePins S mono first X Y neg
    (by simpa only [ite_eq_left va] using fires : (if a < n+n+j.val then wval n C a X Y else false) = true)
  let B := bypass C j b
  let pins := inputPins S P L
  let D := physical pins B
  have mb : Monotone2 B := mono_bypass j b mono
  have correct : ComputesIncidence (residual S P L) D := by
    apply physically_pinned_computes S P L C B comp independent
    intro U V hu hv
    exact eval_incidence_pinned j pair.swap va (stays U V hu hv)
  exact ⟨residual S P L,D,mono_physical pins mb,correct,
    by simp [D,B,size_physical],
    (cross_physical pins (lines n) B).trans_lt (cross_bypass (lines n) C j pair.swap.keep_mem cross),
    Or.inr ⟨P,L,pc,lc,independent,rfl⟩⟩

end PlaneStars8433

namespace PlaneStars8433
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.CrossAnd PEqualNP.GenericRejection

private theorem verified_step (n : Nat) : ReductionStep n := by
  intro S C mono comp pos
  obtain ⟨T,D,dm,dc,sz,less,why⟩ := oneStep S C mono comp pos
  refine ⟨T,D,dm,dc,sz,less,?_⟩
  rcases why with same | ⟨P,L,pc,lc,_,st⟩
  · exact Or.inl same
  · exact Or.inr ⟨P,L,pc,lc,st⟩

theorem circuit_edges_bound {n : Nat} (hn : 0<n) (d : Nat) (S : Fin n → Finset (Fin n))
    (C : Circuit) (deg : DegreeBound S d) (thin : Thin S)
    (mono : Monotone2 C) (comp : ComputesIncidence S C) :
    (edgesOf S).card ≤ 2*C.size + crosses n C*(2*d^2+4) :=
  pinning_bound hn d (verified_step n) S C deg thin mono comp

theorem small_cross_profile {n q : Nat} (hn : n=q^2+q+1) (hq : 199 ≤ q)
    (S : Fin n → Finset (Fin n)) (C : Circuit) (degree : ∀ l, (S l).card=q+1)
    (thin : Thin S) (mono : Monotone2 C) (comp : ComputesIncidence S C)
    (few : 6*crosses n C ≤ q) : n*(q+1) ≤ 3*C.size + 6*crosses n C :=
  condition_small_cross hn hq (verified_step n) S C degree thin mono comp few

theorem official_small_cross : (∀ (x1 x2 : ℕ) (x3 : Fin x2 → Finset (Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),   (199 : ℕ) ≤ x1 →     x2 = x1 ^ (2 : ℕ) + x1 + (1 : ℕ) →       (∀ (x7 : Fin x2), (x3 x7).card = x1 + (1 : ℕ)) →         (∀ (x8 x9 : Fin x2), x8 ≠ x9 → (x3 x8 ∩ x3 x9).card ≤ (1 : ℕ)) →           PEqualNP.MetaComplexity.Monotone2 x4 →             PEqualNP.GenericRejection.ComputesIncidence x3 x4 →               have x11 : ℕ := PEqualNP.CrossAnd.crossCount (x2 + x2) (Finset.map (Fin.natAddEmb x2) Finset.univ) x4;               6*x11 ≤ x1 → ∃ (x12 : ℕ) (x13 : ℕ) (x14 : ℕ) (x15 : Fin x12 → Finset (Fin x2)) (x16 : Fin x12 → Finset (Fin x2)), x12 ≤ x4.size + x11 ∧ x13 + x14 ≤ (2 : ℕ) * x4.size + (94 : ℕ) * x11 ∧ PEqualNP.SharedBlockCost.HasOrCost x2 (Finset.image x15 Finset.univ) x13 ∧ PEqualNP.SharedBlockCost.HasOrCost x2 (Finset.image x16 Finset.univ) x14 ∧ ∀ (x17 x18 : Fin x2), x18 ∈ x3 x17 → ∃ (x20 : Fin x12), x18 ∈ x15 x20 ∧ x17 ∈ x16 x20 ∧ ((((2 : ℕ) ≤ (x16 x20).card ∨ (x15 x20).card ≤ (1 : ℕ)) ∧ ∀ x21 ∈ x16 x20, x18 ∈ x3 x21) ∨ ((2 : ℕ) ≤ (x15 x20).card ∨ (x16 x20).card ≤ (1 : ℕ)) ∧ ∀ x21 ∈ x15 x20, x21 ∈ x3 x17)) := by
  intro q n S C hq hn deg thin mono comp c few
  apply from_numeric q n S C hq hn deg thin mono comp
  have bound := small_cross_profile hn hq S C deg thin mono comp few
  change n*(q+1) ≤ 3*C.size + 95*crosses n C
  omega

end PlaneStars8433

namespace PlaneStars8433.GeometryTail
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.CrossAnd PEqualNP.GenericRejection
open PEqualNP.Outside.L_meta_8433_pinning

variable {n : Nat}

-- At most d+1 line indices become unavailable in one reduction.
theorem lineLoss (S : Fin n → Finset (Fin n)) (R P L : Finset (Fin n)) {d : Nat}
    (pc : P.card ≤ 1) (lc : L.card ≤ 1) (deg : DegreeBound S d) :
    R.card ≤ (R ∩ availableLines S P L).card + (d+1) := by
  classical
  let pencil (p : Fin n) := Finset.univ.filter fun l => p ∈ S l
  have sub : R \ availableLines S P L ⊆ L ∪ P.biUnion pencil := by
    intro l hl
    have off := (Finset.mem_sdiff.mp hl).2
    by_cases h : l ∈ L
    · exact Finset.mem_union_left _ h
    · have nd : ¬ Disjoint (S l) P := fun obj => off (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,obj⟩)
      obtain ⟨p,hpl,hp⟩ := Finset.not_disjoint_iff.mp nd
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpl⟩⟩)
  have u := (Finset.card_biUnion_le (s := P) (t := pencil)).trans
    (Finset.sum_le_sum (fun p _ => deg.2 p))
  simp only [Finset.sum_const, smul_eq_mul] at u
  have m : P.card*d ≤ d := by simpa using Nat.mul_le_mul_right d pc
  have take := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have split := Finset.card_sdiff_add_card_inter R (availableLines S P L)
  omega

-- A surviving line avoids all pinned points. Each pinned line meets it at most once.
theorem degreeLoss (S : Fin n → Finset (Fin n)) (P L : Finset (Fin n)) (l : Fin n)
    (lc : L.card ≤ 1) (thin : Thin S) (live : l ∈ availableLines S P L) :
    (S l).card ≤ (residual S P L l).card + 1 := by
  classical
  obtain ⟨avoid,apart⟩ := (Finset.mem_filter.mp live).2
  have sub : S l \ availablePoints S P L ⊆ L.biUnion (fun k => S l ∩ S k) := by
    intro p hp
    obtain ⟨inLine,off⟩ := Finset.mem_sdiff.mp hp
    have outside : p ∉ P := Finset.disjoint_left.mp apart inLine
    by_contra unseen
    apply off
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside,fun k hk hk' =>
      unseen (Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_inter.mpr ⟨inLine,hk'⟩⟩)⟩
  have cover := (Finset.card_le_card sub).trans (Finset.card_biUnion_le (s := L) (t := fun k => S l ∩ S k))
  have limit := Finset.sum_le_sum (s := L) (f := fun k => (S l ∩ S k).card) (g := fun _ => 1)
    (fun k hk => thin l k (fun eq => avoid (eq ▸ hk)))
  simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one] at limit
  have split := Finset.card_sdiff_add_card_inter (S l) (availablePoints S P L)
  rw [PEqualNP.Outside.L_meta_8433_pinning.residual,ite_eq_left live]
  omega

theorem edgeFloor (S : Fin n → Finset (Fin n)) (R : Finset (Fin n)) (m : Nat)
    (degree : ∀ l ∈ R, m ≤ (S l).card) : R.card*m ≤ (edgesOf S).card := by
  let fiber (l : Fin n) := (S l) ×ˢ ({l} : Finset (Fin n))
  have disj : (R : Set (Fin n)).PairwiseDisjoint fiber := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    rintro ⟨p,l⟩ hi hj
    have i' := Finset.mem_singleton.mp (Finset.mem_product.mp hi).2
    have j' := Finset.mem_singleton.mp (Finset.mem_product.mp hj).2
    exact ne (i'.symm.trans j')
  have sub : R.biUnion fiber ⊆ edgesOf S := by
    intro e he
    obtain ⟨l,_,h⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,h⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_biUnion disj] at count
  have bound := Finset.sum_le_sum degree
  simp [fiber] at count
  simpa using bound.trans count

theorem tracked {d : Nat} (hn : 0 < n) (S : Fin n → Finset (Fin n)) (C : Circuit)
    (deg : DegreeBound S d) (thin : Thin S) (mono : Monotone2 C) (comp : ComputesIncidence S C)
    (R : Finset (Fin n)) (m : Nat) (degree : ∀ l ∈ R, m ≤ (S l).card) :
    (R.card - crosses n C*(d+1))*(m-crosses n C) ≤ 2*(C.size+2*crosses n C) := by
  generalize h : crosses n C = k
  induction k using Nat.strong_induction_on generalizing S C R m with
  | ind k ih =>
    by_cases zero : k=0
    · have base := (edgeFloor S R m degree).trans (noCrossEdges S C hn thin mono comp (h.trans zero))
      simpa [zero] using base
    obtain ⟨T,D,dm,dc,sz,less,reason⟩ := oneStep S C mono comp (by change 0 < crosses n C; omega)
    have next : ∃ U : Finset (Fin n), (∀ l, T l ⊆ S l) ∧ R.card ≤ U.card + (d+1) ∧
        ∀ l ∈ U, m-1 ≤ (T l).card := by
      rcases reason with rfl | ⟨P,L,pc,lc,_,rfl⟩
      · exact ⟨R,fun _ => Finset.Subset.rfl,by omega,fun l hl => (Nat.sub_le _ _).trans (degree l hl)⟩
      · refine ⟨R ∩ availableLines S P L,residual_sub S P L,lineLoss S R P L pc lc deg,?_⟩
        intro l hl
        obtain ⟨hr,al⟩ := Finset.mem_inter.mp hl
        have a := degreeLoss S P L l lc thin al
        have b := degree l hr
        omega
    obtain ⟨U,sub,uc,ud⟩ := next
    change crosses n D < crosses n C at less
    have result :=  ih (crosses n D) (by omega) T D (sub_degree sub deg) (sub_thin sub thin)
      dm dc U (m-1) ud rfl
    have kcap := Nat.mul_le_mul_right (d+1) (show crosses n D+1 ≤ k by omega)
    rw [Nat.add_mul,Nat.one_mul] at kcap
    exact (Nat.mul_le_mul (show R.card-k*(d+1) ≤ U.card-crosses n D*(d+1) by omega)
      (show m-k ≤ (m-1)-crosses n D by omega)).trans (result.trans (by omega))

theorem uniform {q : Nat} (S : Fin n → Finset (Fin n)) (C : Circuit) (hq : 0 < q)
    (hn : n=q^2+q+1) (degree : ∀ l, (S l).card = q+1) (thin : Thin S)
    (mono : Monotone2 C) (comp : ComputesIncidence S C) :
    (n-crosses n C*(q+2))*(q+1-crosses n C) ≤ 2*(C.size+2*crosses n C) := by
  have deg : DegreeBound S (q+1) := ⟨fun l => (degree l).le,MixedPricing.point_degree hq hn S degree thin⟩
  have cap := tracked (by omega : 0<n) S C deg thin mono comp Finset.univ (q+1)
    (fun l _ => (degree l).ge)
  simpa [Nat.add_assoc] using cap

end PlaneStars8433.GeometryTail

namespace PlaneStars8433

theorem retained_two_thirds (q n c : Nat) (hn : n=q^2+q+1) (hc : 11*c≤2*q) :
    2*(n*(q+1)) ≤ 3*((n-c*(q+2))*(q+1-c)) := by
  have prod := Nat.mul_le_mul_right (q+2) hc
  have safe : c*(q+2) ≤ n := by nlinarith only [prod,hn]
  have safe' : c ≤ q+1 := by omega
  have h1 := Nat.sub_add_cancel safe
  have h2 := Nat.sub_add_cancel safe'
  have lft : 9*q^2+7*q+11 ≤ 11*(n-c*(q+2)) := by nlinarith only [prod,h1,hn]
  have rgt : 9*q+11 ≤ 11*(q+1-c) := by omega
  have total := Nat.mul_le_mul lft rgt
  rw [hn] at total ⊢
  nlinarith only [total]

theorem budget_of_retention {q n c s t : Nat} (hn : n=q^2+q+1) (few : 11*c≤2*q)
    (remaining : (n-c*(q+2))*(q+1-c) ≤ t) (terminal : t ≤ 2*(s+2*c)) :
    n*(q+1) ≤ 3*s+6*c := by
  have mass := retained_two_thirds q n c hn few
  omega

end PlaneStars8433

namespace PlaneStars8433
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection

theorem uniform_price {q n : Nat} (S : Fin n → Finset (Fin n)) (C : Circuit)
    (hq : 199 ≤ q) (hn : n=q^2+q+1) (degree : ∀ l, (S l).card = q+1) (thin : Thin S)
    (mono : Monotone2 C) (comp : ComputesIncidence S C) (few : 11*crosses n C ≤ 2*q) :
    n*(q+1) ≤ 3*C.size+6*crosses n C := by
  have retained := GeometryTail.uniform S C (by omega) hn degree thin mono comp
  exact budget_of_retention hn few retained (le_refl _)

theorem improved_official : (∀ (x1 x2 : ℕ) (x3 : Fin x2 → Finset (Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),   (199 : ℕ) ≤ x1 →     x2 = x1 ^ (2 : ℕ) + x1 + (1 : ℕ) →       (∀ (x7 : Fin x2), (x3 x7).card = x1 + (1 : ℕ)) →         (∀ (x8 x9 : Fin x2), x8 ≠ x9 → (x3 x8 ∩ x3 x9).card ≤ (1 : ℕ)) →           PEqualNP.MetaComplexity.Monotone2 x4 →             PEqualNP.GenericRejection.ComputesIncidence x3 x4 →               have x11 : ℕ := PEqualNP.CrossAnd.crossCount (x2 + x2) (Finset.map (Fin.natAddEmb x2) Finset.univ) x4;               11*x11 ≤ 2*x1 → ∃ (x12 : ℕ) (x13 : ℕ) (x14 : ℕ) (x15 : Fin x12 → Finset (Fin x2)) (x16 : Fin x12 → Finset (Fin x2)), x12 ≤ x4.size + x11 ∧ x13 + x14 ≤ (2 : ℕ) * x4.size + (94 : ℕ) * x11 ∧ PEqualNP.SharedBlockCost.HasOrCost x2 (Finset.image x15 Finset.univ) x13 ∧ PEqualNP.SharedBlockCost.HasOrCost x2 (Finset.image x16 Finset.univ) x14 ∧ ∀ (x17 x18 : Fin x2), x18 ∈ x3 x17 → ∃ (x20 : Fin x12), x18 ∈ x15 x20 ∧ x17 ∈ x16 x20 ∧ ((((2 : ℕ) ≤ (x16 x20).card ∨ (x15 x20).card ≤ (1 : ℕ)) ∧ ∀ x21 ∈ x16 x20, x18 ∈ x3 x21) ∨ ((2 : ℕ) ≤ (x15 x20).card ∨ (x16 x20).card ≤ (1 : ℕ)) ∧ ∀ x21 ∈ x15 x20, x21 ∈ x3 x17)) := by
  intro q n S C hq hn degrees thin mono comp c few
  apply from_numeric q n S C hq hn degrees thin mono comp
  have bound := uniform_price S C hq hn degrees thin mono comp few
  change n*(q+1) ≤ 3*C.size + 95*crosses n C
  omega

end PlaneStars8433

#print axioms PlaneStars8433.circuit_edges_bound
#print axioms PlaneStars8433.GeometryTail.uniform
#print axioms PlaneStars8433.improved_official

namespace PlaneStars8433.Weights
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.CrossAnd PEqualNP.GenericRejection
open PEqualNP.MetaComplexity.NestedCover PEqualNP.SyntacticMultilinear
open PEqualNP.Outside PEqualNP.Outside.L_meta_8433_pinning PEqualNP.Outside.L_meta_8433_bypass PhysicalPin

def mixed {n} (M X : Finset (Fin n)) : Prop :=
  (X ∩ M).Nonempty ∧ (X \ M).Nonempty

theorem mixed_mono {n} {M X Y : Finset (Fin n)} (le : X ⊆ Y) (h : mixed M X) : mixed M Y :=
  ⟨h.1.mono (Finset.inter_subset_inter_right le),h.2.mono (Finset.sdiff_subset_sdiff le Finset.Subset.rfl)⟩

def heavy {n} (M : Finset (Fin n)) (C : Circuit) (j : Nat) : Prop :=
  (gateAt C j).op = .and ∧ (gateAt C j).inputs.length = 2 ∧
  ∀ u ∈ (gateAt C j).inputs, mixed M (operandSupport n C j u)

noncomputable instance {n} (M : Finset (Fin n)) (C : Circuit) (j : Nat) : Decidable (heavy M C j) :=
  Classical.propDecidable _

noncomputable def heavySet {n} (M : Finset (Fin n)) (C : Circuit) : Finset Nat := by
  classical
  exact (Finset.range C.size).filter (heavy M C)

noncomputable def heavyCount {n} (M : Finset (Fin n)) (C : Circuit) : Nat := (heavySet M C).card

theorem heavy_cross {n} {M : Finset (Fin n)} {C : Circuit} {j} (h : heavy M C j) : IsCrossAnd n M C j := by
  obtain ⟨op,ar,all⟩ := h
  obtain ⟨u,v,eq⟩ := List.length_eq_two.mp ar
  refine ⟨op,ar,Or.inl ?_⟩
  have hu := (all u (by simp [eq])).1
  have hv := (all v (by simp [eq])).1
  simpa [eq] using And.intro hu hv

theorem heavy_le_cross {n} (M : Finset (Fin n)) (C : Circuit) : heavyCount M C ≤ crossCount n M C := by
  classical
  apply Finset.card_le_card
  intro j h
  obtain ⟨hj,he⟩ := Finset.mem_filter.mp (show j ∈ (Finset.range C.size).filter (heavy M C) from h)
  exact Finset.mem_filter.mpr ⟨hj,heavy_cross he⟩

open PEqualNP.Outside.L_meta_7007 in
private theorem all_supports {n} (C : Circuit) (k : Fin C.size) (keep : Nat)
    (mem : keep ∈ C.gates[k.val].inputs) : ∀ w, support n (bypass C k keep) w ⊆ support n C w := by
  let L := [keep]
  have hsub := support_bypass (n:=n) C k mem
  set g' : Gate := { op := GateOp.or, inputs := L } with hg'
  set C' : Circuit := { gates := C.gates.set k g', output := C.output } with hC'
  have hk : (k : ℕ) < C.gates.length := k.isLt
  have hlen' : C'.gates.length = C.gates.length := by simp [hC']
  set s0 : List (Finset (Fin n)) := List.ofFn fun i : Fin n => ({i} : Finset (Fin n))
  set P : List (Finset (Fin n)) := (C.gates.take k).foldl supportStep s0 with hP
  have hP_len : P.length = n + k := by
    rw [hP, fold_len, List.length_ofFn, List.length_take]; omega
  have hsplit : supports n C =
      (C.gates.drop (k + 1)).foldl supportStep (supportStep P C.gates[(k : ℕ)]) := by
    unfold supports
    conv_lhs => rw [← List.take_append_drop k C.gates, List.drop_eq_getElem_cons hk,
      List.foldl_append, List.foldl_cons]
  have hk' : (k : ℕ) < C'.gates.length := by rw [hlen']; exact hk
  have htake : C'.gates.take k = C.gates.take k := by
    simp [hC', List.take_set_of_le (le_refl _)]
  have hdrop : C'.gates.drop (k + 1) = C.gates.drop (k + 1) := by
    simp [hC', List.drop_set_of_lt (Nat.lt_succ_self _)]
  have hget : C'.gates[(k : ℕ)] = g' := by simp [hC']
  have hsplit' : supports n C' =
      (C.gates.drop (k + 1)).foldl supportStep (supportStep P g') := by
    unfold supports
    conv_lhs => rw [← List.take_append_drop k C'.gates, List.drop_eq_getElem_cons hk',
      List.foldl_append, List.foldl_cons]
    rw [htake, hdrop, hget]
  -- the replaced position
  have hA : SLe (supportStep P g') (supportStep P C.gates[(k : ℕ)]) := by
    refine ⟨by simp [supportStep], ?_⟩
    intro w
    rcases lt_trichotomy w P.length with hlt | heq | hgt
    · rw [supportStep, supportStep, List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hlt]
    · have e1 : support n C' (n + k) = (supportStep P g').getD w ∅ := by
        unfold support
        rw [hsplit', fold_getD _ _ _ (by rw [supportStep_length]; omega), heq, hP_len]
      have e2 : support n C (n + k) = (supportStep P C.gates[(k : ℕ)]).getD w ∅ := by
        unfold support
        rw [hsplit, fold_getD _ _ _ (by rw [supportStep_length]; omega), heq, hP_len]
      rw [← e1, ← e2]
      exact hsub
    · rw [List.getD_eq_default _ _ (by rw [supportStep_length]; omega)]
      exact Finset.empty_subset _
  have hall : ∀ w, support n C' w ⊆ support n C w := by
    intro w
    have h := (fold_mono (C.gates.drop (k + 1)) _ _ hA).2 w
    unfold support
    rw [hsplit', hsplit]
    exact h
  exact hall

theorem heavy_before_bypass {n} (M : Finset (Fin n)) (C : Circuit) (k : Fin C.size) (keep : Nat)
    (hm : keep ∈ C.gates[k.val].inputs) (j : Nat) (hj : j<C.size) (he : heavy M (bypass C k keep) j) :
    j≠k ∧ heavy M C j := by
  have kd : j≠k := by
    intro eq
    subst j
    have op := he.1
    have inside : k.val < C.gates.length := k.isLt
    simp [gateAt,bypass,List.getD_eq_getElem?_getD,inside] at op
  have gg : gateAt (bypass C k keep) j = gateAt C j := by
    simp [gateAt,bypass,List.getD_eq_getElem?_getD,Ne.symm kd]
  have reads (u) : operandSupport n (bypass C k keep) j u ⊆ operandSupport n C j u := by
    unfold operandSupport
    split
    · exact all_supports C k keep hm u
    · exact Finset.Subset.rfl
  unfold heavy at he ⊢
  rw [gg] at he
  exact ⟨kd,he.1,he.2.1,fun u h => mixed_mono (reads u) (he.2.2 u h)⟩

theorem heavy_bypass {n} (M : Finset (Fin n)) (C : Circuit) (k : Fin C.size) (keep : Nat)
    (hm : keep ∈ C.gates[k.val].inputs) :
    heavyCount M (bypass C k keep) + (if heavy M C k then 1 else 0) ≤ heavyCount M C := by
  classical
  have inc : heavySet M (bypass C k keep) ⊆ (heavySet M C).erase k := by
    intro j hj
    obtain ⟨range,he⟩ := Finset.mem_filter.mp (show j ∈ (Finset.range (bypass C k keep).size).filter _ from hj)
    have old : j<C.size := by simpa using Finset.mem_range.mp range
    obtain ⟨ne,oh⟩ := heavy_before_bypass M C k keep hm j old he
    exact Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr old,oh⟩⟩
  have card := Finset.card_le_card inc
  unfold heavyCount
  by_cases h : heavy M C k
  · have mem : k.val ∈ heavySet M C := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr k.isLt,h⟩
    rw [if_pos h,←Finset.card_erase_add_one mem]
    omega
  · simp only [if_neg h,Nat.add_zero]
    exact card.trans (Finset.card_le_card (Finset.erase_subset _ _))

private theorem heavy_pin_before {n} (pins : Fin n → Option Bool) (M : Finset (Fin n)) (C : Circuit)
    (j : Nat) (hj : j < C.gates.length) (h : heavy M (physical pins C) (j+2)) : heavy M C j := by
  have eq : gateAt (physical pins C) (j+2) = rewire pins (gateAt C j) := by
    simp [gateAt,physical,List.getD_eq_getElem?_getD,hj]
  unfold heavy at h ⊢
  rw [eq] at h
  refine ⟨h.1,by simpa [rewire] using h.2.1,?_⟩
  intro u hu
  exact mixed_mono (operand_physical pins C j u) (h.2.2 (route pins u)
    (List.mem_map.mpr ⟨u,hu,rfl⟩))

theorem heavy_pin {n} (pins : Fin n → Option Bool) (M : Finset (Fin n)) (C : Circuit) :
    heavyCount M (physical pins C) ≤ heavyCount M C := by
  classical
  have lower (j : Nat) (h : j ∈ heavySet M (physical pins C)) : 2≤j := by
    have cross := heavy_cross (Finset.mem_filter.mp (show j ∈ (Finset.range _).filter _ from h)).2
    by_contra! lt
    have cases : j=0 ∨ j=1 := by omega
    rcases cases with rfl|rfl <;> simp [IsCrossAnd,gateAt,physical,List.getD_eq_getElem?_getD] at cross
  unfold heavyCount
  apply Finset.card_le_card_of_injOn (fun j => j-2)
  · intro j h
    have low := lower j h
    obtain ⟨rg,he⟩ := Finset.mem_filter.mp (show j ∈ (Finset.range (physical pins C).size).filter _ from h)
    have bound := Finset.mem_range.mp rg
    rw [size_physical] at bound
    have old : j-2<C.size := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr old,
      heavy_pin_before pins M C (j-2) old (by simpa [Nat.sub_add_cancel low] using he)⟩
  · intro i hi j hj eq
    change i-2=j-2 at eq
    have li := lower i hi
    have lj := lower j hj
    omega

end PlaneStars8433.Weights

namespace PlaneStars8433.Weights
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection PEqualNP.CrossAnd
open PEqualNP.SyntacticMultilinear PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_4592 PEqualNP.Outside.L_meta_8433_bypass
open PEqualNP.Outside.L_meta_8433_pinning PhysicalPin

private theorem order_operands {n} (C : Circuit) (j : Fin C.size) (hc : IsCrossAnd (n+n) (lines n) C j) :
    ∃ a b, AndPair C j a b ∧ a < n+n+j ∧ b < n+n+j ∧
      (¬heavy (lines n) C j → ¬mixed (lines n) (support (n+n) C a)) := by
  classical
  obtain ⟨a,b,pair,va,vb⟩ := operands_of_cross (lines n) C j hc
  by_cases ma : mixed (lines n) (support (n+n) C a)
  · by_cases mb : mixed (lines n) (support (n+n) C b)
    · have hh : heavy (lines n) C j := by
        refine ⟨hc.1,hc.2.1,?_⟩
        intro u hm
        have eq : gateAt C j = C.gates[j.val] := by
          have inside : j.val < C.gates.length := j.isLt
          simp [gateAt,List.getD_eq_getElem?_getD,inside]
        rw [eq] at hm
        have which : u=a ∨ u=b := by
          rcases pair.2 with p|p <;> simp [p] at hm <;> tauto
        rcases which with rfl|rfl
        · simpa [operandSupport,va] using ma
        · simpa [operandSupport,vb] using mb
      exact ⟨a,b,pair,va,vb,fun nh => False.elim (nh hh)⟩
    · exact ⟨b,a,pair.swap,vb,va,fun _ => mb⟩
  · exact ⟨a,b,pair,va,vb,fun _ => ma⟩

private theorem economical_pins {n} (S : Fin n → Finset (Fin n)) (C : Circuit) (j : Fin C.size)
    (a : Nat) (mono : Monotone2 C) (first : ∀ i < j.val, ¬IsCrossAnd (n+n) (lines n) C i)
    (va : a < n+n+j.val)
    (cheap : ¬heavy (lines n) C j → ¬mixed (lines n) (support (n+n) C a))
    (X Y : Finset (Fin n)) (neg : IsFalseInput S X Y) (fire : wval n C a X Y = true) :
    ∃ P L : Finset (Fin n), P.card+L.card ≤ 1+(if heavy (lines n) C j then 1 else 0) ∧
      IsFalseInput S P L ∧ ∀ U V, P ⊆ U → L ⊆ V → wval n C a U V = true := by
  classical
  obtain ⟨P,_,L,_,pc,lc,ind,stays⟩ := negativePins S mono first X Y neg
    (by simpa only [ite_eq_left va] using fire : (if a<n+n+j.val then wval n C a X Y else false)=true)
  by_cases hh : heavy (lines n) C j
  · exact ⟨P,L,by simp [hh]; omega,ind,stays⟩
  have hw : a < n+n+C.gates.length := by have h := j.isLt; change j.val<C.gates.length at h; omega
  have firing := stays P L Finset.Subset.rfl Finset.Subset.rfl
  have pure := cheap hh
  by_cases points : (support (n+n) C a \ lines n).Nonempty
  · have noL : Disjoint (support (n+n) C a) (lines n) := by
      apply Finset.disjoint_left.mpr
      intro x hx hm; exact pure ⟨⟨_,Finset.mem_inter.mpr ⟨hx,hm⟩⟩,points⟩
    have atP : wval n C a P ∅ = true := by
      rw [←firing]
      apply wval_eq_of_support a hw
      intro k hk
      exact ⟨fun _ _ => Iff.rfl,fun l e => False.elim (Finset.disjoint_left.mp noL hk (e ▸ fin_natAdd_mem_M l))⟩
    exact ⟨P,∅,by simpa [hh] using pc,by simp [IsFalseInput],
      fun U V hu hv => wval_mono mono hu hv a atP⟩
  · have onlyL : support (n+n) C a ⊆ lines n := by
      intro k hk
      by_contra h
      exact points ⟨k,Finset.mem_sdiff.mpr ⟨hk,h⟩⟩
    have atL : wval n C a ∅ L = true := by
      rw [←firing]
      apply wval_eq_of_support a hw
      intro k hk
      exact ⟨fun p e => False.elim (fin_castAdd_not_mem_M p (e ▸ onlyL hk)),fun _ _ => Iff.rfl⟩
    exact ⟨∅,L,by simpa [hh] using lc,by simp [IsFalseInput],
      fun U V hu hv => wval_mono mono hu hv a atL⟩

theorem weighted_step {n} (S : Fin n → Finset (Fin n)) (C : Circuit) (mono : Monotone2 C)
    (comp : ComputesIncidence S C) (pos : 0 < crossCount (n+n) (lines n) C) :
    ∃ (T : Fin n → Finset (Fin n)) (D : Circuit) (e : Nat), Monotone2 D ∧ ComputesIncidence T D ∧
      D.size ≤ C.size+2 ∧ crossCount (n+n) (lines n) D < crossCount (n+n) (lines n) C ∧
      e+crossCount (n+n) (lines n) D+heavyCount (lines n) D ≤
        crossCount (n+n) (lines n) C+heavyCount (lines n) C ∧
      (T=S ∨ ∃ P L : Finset (Fin n), P.card+L.card ≤ e ∧ T = residual S P L) := by
  classical
  let marked := (Finset.range C.gates.length).filter (IsCrossAnd (n+n) (lines n) C)
  have existsGate : marked.Nonempty := Finset.card_pos.mp pos
  let k := marked.min' existsGate
  have markedGate : k ∈ marked := Finset.min'_mem marked existsGate
  obtain ⟨range,hc⟩ := Finset.mem_filter.mp markedGate
  let j : Fin C.size := ⟨k,Finset.mem_range.mp range⟩
  have cross : IsCrossAnd (n+n) (lines n) C j := hc
  have first : ∀ i < j.val, ¬IsCrossAnd (n+n) (lines n) C i := by
    intro i small h
    have mem : i ∈ marked := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (small.trans j.isLt),h⟩
    exact (Nat.not_le_of_gt small) (Finset.min'_le marked i mem)
  obtain ⟨a,b,pair,va,vb,cheap⟩ := order_operands C j cross
  by_cases sound : ∀ X Y, wval n C a X Y = true → incidenceFun S X Y = true
  · have lower := cross_bypass (lines n) C j pair.keep_mem cross
    have heavyLess := heavy_bypass (lines n) C j a pair.keep_mem
    exact ⟨S,bypass C j a,0,mono_bypass j a mono,computes_if_sound mono comp j pair va sound,
      by simp,lower,by omega,Or.inl rfl⟩
  push Not at sound
  obtain ⟨X,Y,fires,bad⟩ := sound
  have neg : IsFalseInput S X Y := by
    intro l hl
    apply Finset.disjoint_left.mpr
    intro p hp hx
    exact bad (decide_eq_true ⟨p,hx,l,hl,hp⟩)
  obtain ⟨P,L,bill,ind,stays⟩ := economical_pins S C j a mono first va cheap X Y neg fires
  let B := bypass C j b
  let pins := inputPins S P L
  let D := physical pins B
  have mb : Monotone2 B := mono_bypass j b mono
  have correct : ComputesIncidence (residual S P L) D := by
    apply physically_pinned_computes S P L C B comp ind
    intro U V hu hv
    exact eval_incidence_pinned j pair.swap va (stays U V hu hv)
  have cLess := (cross_physical pins (lines n) B).trans_lt (cross_bypass (lines n) C j pair.swap.keep_mem cross)
  have cost1 := heavy_bypass (lines n) C j b pair.swap.keep_mem
  have cost2 := heavy_pin pins (lines n) B
  change heavyCount (lines n) B + _ ≤ _ at cost1
  refine ⟨residual S P L,D,1+(if heavy (lines n) C j then 1 else 0),mono_physical pins mb,correct,
    by simp [D,B,size_physical],cLess,?_,Or.inr ⟨P,L,bill,rfl⟩⟩
  dsimp only [D]
  omega

end PlaneStars8433.Weights

namespace PlaneStars8433.Weights
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection
open PEqualNP.Outside.L_meta_8433_pinning

theorem cost_of_pins {n d : Nat} (S : Fin n → Finset (Fin n)) (P L : Finset (Fin n))
    (deg : DegreeBound S d) : (edgesOf S).card ≤ (edgesOf (residual S P L)).card+(P.card+L.card)*d^2 := by
  let E := edgesOf S
  have pd (p : Fin n) : (E.filter fun e => e.1=p).card ≤ d := by
    simpa [E,point_slice,Finset.card_product] using deg.2 p
  have ld (l : Fin n) : (E.filter fun e => e.2=l).card ≤ d := by
    simpa [E,line_slice,Finset.card_product] using deg.1 l
  have left : (aroundLines E L).card ≤ L.card*d := calc
    _ ≤ ∑ l ∈ L, ((E.filter fun e => e.2=l).image Prod.fst).card := Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ L, d := Finset.sum_le_sum (fun l _ => le_trans Finset.card_image_le (ld l))
    _ = _ := by simp
  have right : (aroundPoints E P).card ≤ P.card*d := calc
    _ ≤ ∑ p ∈ P, ((E.filter fun e => e.1=p).image Prod.snd).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ P, d := Finset.sum_le_sum (fun p _ => le_trans Finset.card_image_le (pd p))
    _ = _ := by simp
  rw [residual_edges]
  apply (incidence_loss d E _ _ (fun p _ => pd p) (fun l _ => ld l)).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (L.card*d+P.card*d)*d := Nat.mul_le_mul_right _ (Nat.add_le_add left right)
    _ = _ := by ring

theorem weighted_edges {n : Nat} (hn : 0<n) (d : Nat) (S : Fin n → Finset (Fin n))
    (C : Circuit) (deg : DegreeBound S d) (thin : Thin S)
    (mono : Monotone2 C) (comp : ComputesIncidence S C) :
    (edgesOf S).card ≤ 2*C.size+4*crosses n C+(crosses n C+heavyCount (lines n) C)*d^2 := by
  generalize h : crosses n C = k
  induction k using Nat.strong_induction_on generalizing S C with
  | ind k ih =>
    by_cases zero : k=0
    · have z := noCrossEdges S C hn thin mono comp (h.trans zero)
      omega
    · obtain ⟨T,D,e,dm,dc,ds,dd,bill,why⟩ := weighted_step S C mono comp (by change 0<crosses n C; omega)
      change crosses n D < crosses n C at dd
      change e+crosses n D+heavyCount (lines n) D ≤ crosses n C+heavyCount (lines n) C at bill
      have retain : (∀ l, T l ⊆ S l) ∧ (edgesOf S).card ≤ (edgesOf T).card+e*d^2 := by
        rcases why with rfl|⟨P,L,small,rfl⟩
        · exact ⟨fun _ => Finset.Subset.rfl,Nat.le_add_right _ _⟩
        · exact ⟨residual_sub S P L,(cost_of_pins S P L deg).trans (Nat.add_le_add_left
            (Nat.mul_le_mul_right _ small) _)⟩
      have sub := ih (crosses n D) (by omega) T D (sub_degree retain.1 deg)
        (sub_thin retain.1 thin) dm dc rfl
      rw [h] at bill
      have mult := Nat.mul_le_mul_right (d^2) bill
      simp only [Nat.add_mul] at mult sub ⊢
      omega

theorem weighted_price {n q : Nat} (hn : n=q^2+q+1) (hq : 199 ≤ q)
    (S : Fin n → Finset (Fin n)) (C : Circuit) (degree : ∀ l, (S l).card=q+1)
    (thin : Thin S) (mono : Monotone2 C) (comp : ComputesIncidence S C)
    (few : 3*(crosses n C+heavyCount (lines n) C) ≤ q) : n*(q+1) ≤ 3*C.size+6*crosses n C := by
  have deg : DegreeBound S (q+1) := ⟨fun l => (degree l).le,
    MixedPricing.point_degree (by omega) hn S degree thin⟩
  have bound := weighted_edges (show 0<n by rw [hn]; omega) _ S C deg thin mono comp
  rw [edges_count S degree] at bound
  have cap := Nat.mul_le_mul_right ((q+1)^2) few
  rw [Nat.mul_assoc] at cap
  have mass : n*(q+1)=q*(q+1)^2+(q+1) := by rw [hn]; ring
  omega

theorem combined_official : (∀ (x1 x2 : ℕ) (x3 : Fin x2 → Finset (Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),   (199 : ℕ) ≤ x1 →     x2 = x1 ^ (2 : ℕ) + x1 + (1 : ℕ) →       (∀ (x7 : Fin x2), (x3 x7).card = x1 + (1 : ℕ)) →         (∀ (x8 x9 : Fin x2), x8 ≠ x9 → (x3 x8 ∩ x3 x9).card ≤ (1 : ℕ)) →           PEqualNP.MetaComplexity.Monotone2 x4 →             PEqualNP.GenericRejection.ComputesIncidence x3 x4 →               have x11 : ℕ := PEqualNP.CrossAnd.crossCount (x2 + x2) (Finset.map (Fin.natAddEmb x2) Finset.univ) x4;               (11*x11 ≤ 2*x1 ∨ 3*(x11+heavyCount (lines x2) x4) ≤ x1) → ∃ (x12 : ℕ) (x13 : ℕ) (x14 : ℕ) (x15 : Fin x12 → Finset (Fin x2)) (x16 : Fin x12 → Finset (Fin x2)), x12 ≤ x4.size + x11 ∧ x13 + x14 ≤ (2 : ℕ) * x4.size + (94 : ℕ) * x11 ∧ PEqualNP.SharedBlockCost.HasOrCost x2 (Finset.image x15 Finset.univ) x13 ∧ PEqualNP.SharedBlockCost.HasOrCost x2 (Finset.image x16 Finset.univ) x14 ∧ ∀ (x17 x18 : Fin x2), x18 ∈ x3 x17 → ∃ (x20 : Fin x12), x18 ∈ x15 x20 ∧ x17 ∈ x16 x20 ∧ ((((2 : ℕ) ≤ (x16 x20).card ∨ (x15 x20).card ≤ (1 : ℕ)) ∧ ∀ x21 ∈ x16 x20, x18 ∈ x3 x21) ∨ ((2 : ℕ) ≤ (x15 x20).card ∨ (x16 x20).card ≤ (1 : ℕ)) ∧ ∀ x21 ∈ x15 x20, x21 ∈ x3 x17)) := by
  intro q n S C hq hn degrees thin mono comp c few
  apply from_numeric q n S C hq hn degrees thin mono comp
  have bound : n*(q+1) ≤ 3*C.size+6*crosses n C := by
    rcases few with few|few
    · exact uniform_price S C hq hn degrees thin mono comp few
    · exact weighted_price hn hq S C degrees thin mono comp few
  change n*(q+1) ≤ 3*C.size + 95*crosses n C
  omega

end PlaneStars8433.Weights

#print axioms PlaneStars8433.Weights.weighted_edges
#print axioms PlaneStars8433.Weights.combined_official

namespace PlaneStars8433.Sharp
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.GenericRejection PEqualNP.SyntacticMultilinear PEqualNP.CrossAnd PEqualNP.Outside.L_meta_4592

lemma pick_le {n} {A : Finset (Fin n)} {p : Fin n} (hp : p ∈ A) (d : Fin n) : pick A d ≤ p := by
  have he : A.Nonempty := ⟨p,hp⟩
  simpa [pick,he] using Finset.min'_le A p hp

lemma pick_small_card {n} {A : Finset (Fin n)} {p : Fin n} (d : Fin n)
    (hp : p ∈ A) (ne : p ≠ pick A d) : 2 ≤ A.card := by
  by_contra! small
  exact ne (Finset.card_le_one.mp (by omega) _ hp _ (pick_mem ⟨_,hp⟩ d))

lemma merge_cases {n} (A B : Finset (Fin n)) (d p : Fin n)
    (hp : p ∈ A ∪ B) (ne : p ≠ pick (A ∪ B) d) :
    (p ∈ A ∧ p ≠ pick A d) ∨ (p ∈ B ∧ p ≠ pick B d) ∨
    p = max (pick A d) (pick B d) := by
  by_cases ha : p ∈ A ∧ p ≠ pick A d
  · exact Or.inl ha
  by_cases hb : p ∈ B ∧ p ≠ pick B d
  · exact Or.inr (Or.inl hb)
  right; right
  have base := pick_mem ⟨_,hp⟩ d
  have lt : pick (A ∪ B) d < p := lt_of_le_of_ne (pick_le hp d) ne.symm
  rcases Finset.mem_union.mp hp with ap|bp
  · have e : p = pick A d := by by_contra h; exact ha ⟨ap,h⟩
    rcases Finset.mem_union.mp base with ab|bb
    · have impossible := pick_le ab d
      omega
    · have low := pick_le bb d
      rw [max_eq_left (by omega)]; exact e
  · have e : p = pick B d := by by_contra h; exact hb ⟨bp,h⟩
    rcases Finset.mem_union.mp base with ab|bb
    · have low := pick_le ab d
      rw [max_eq_right (by omega)]; exact e
    · have impossible := pick_le bb d
      omega

def blending (n : ℕ) (C : Circuit) (j : Fin C.size) : Prop :=
  let M := Finset.map (Fin.natAddEmb n) (Finset.univ : Finset (Fin n))
  let W := support (n+n) C (n+n+j.val)
  C.gates[j.val].op = .or ∧ C.gates[j.val].inputs.length = 2 ∧ ¬Disjoint W M ∧ ¬W ⊆ M

noncomputable def labels (n : ℕ) (d : Fin n) (C : Circuit) (j : Fin C.size) : Fin n × Fin n × Fin 3 :=
  let g := C.gates[j.val]
  let w := n+n+j.val
  let M := Finset.map (Fin.natAddEmb n) (Finset.univ : Finset (Fin n))
  match g.op, g.inputs with
  | .or, [a,b] =>
    if Disjoint (support (n+n) C w) M then
      let A := effPts n C w a
      let B := effPts n C w b
      (pick (A ∪ B) d,max (pick A d) (pick B d),1)
    else if support (n+n) C w ⊆ M then
      let A := effLns n C w a
      let B := effLns n C w b
      (pick (A ∪ B) d,max (pick A d) (pick B d),2)
    else (d,d,1)
  | .and, [a,b] =>
    if Disjoint (support (n+n) C a) M ∧ support (n+n) C b ⊆ M then
      (pick (pts n C a) d,pick (lns n C b) d,0)
    else (pick (pts n C b) d,pick (lns n C a) d,0)
  | _, _ => (d,d,0)


theorem labels_of_blending {n} (d : Fin n) (C : Circuit) (j : Fin C.size) (h : blending n C j) :
    labels n d C j = (d,d,1) := by
  obtain ⟨op,ar,hp,hl⟩ := h
  obtain ⟨a,b,eq⟩ := List.length_eq_two.mp ar
  simp [labels,op,eq,hp,hl]


lemma rep_point {n : ℕ} {d0 : Fin n} {C : Circuit} (hmono : Monotone2 C)
    (hno : ∀ j < C.gates.length, ¬ IsCrossAnd (n + n) (Finset.map (Fin.natAddEmb n) Finset.univ) C j) :
    ∀ w < n + n + C.gates.length,
      Disjoint (support (n + n) C w) (Finset.map (Fin.natAddEmb n) Finset.univ) →
      wval n C w ∅ ∅ = false →
      2 ≤ (pts n C w).card →
      ∀ p ∈ pts n C w, p ≠ pick (pts n C w) d0 → ∃ j : Fin C.size,
        (labels n d0 C j).2.2 = 1 ∧
        (labels n d0 C j).1 ≠ (labels n d0 C j).2.1 ∧
        p = (labels n d0 C j).2.1 ∧
        (labels n d0 C j).1 ∈ pts n C w ∧
        (labels n d0 C j).2.1 ∈ pts n C w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hdisj h00 hcard p hp nonrep
    by_cases hw1 : w < n
    · have hsub : pts n C w ⊆ {⟨w, hw1⟩} := by
        intro q hq
        simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [wval_lt_in C w (by omega), incidenceInput_getD_left {q} ∅ w hw1] at hq
        simp only [decide_eq_true_eq, Finset.mem_singleton] at hq ⊢
        exact Fin.ext (Fin.val_eq_of_eq hq).symm
      have hc1 : (pts n C w).card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
      omega
    · by_cases hw2 : w < n + n
      · have hm : Fin.natAdd n ⟨w - n, by omega⟩ ∈ support (n + n) C w := by
          rw [support_input (n + n) C w hw2]; simp [Fin.ext_iff]; omega
        exact (Finset.disjoint_left.1 hdisj hm (fin_natAdd_mem_M _)).elim
      · set j := w - (n + n)
        have hj : j < C.gates.length := by omega
        have hweq : w = n + n + j := by omega
        have hgj := hmono C.gates[j] (List.getElem_mem hj)
        rcases hgj with ⟨hop, hlen⟩
        rcases hop with hop | hop
        · rcases hins : C.gates[j].inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l3⟩⟩⟩
          · rw [hweq, wval_gate C j hj, hins, hop] at h00; cases h00
          · rw [hweq, wval_gate C j hj, hins, hop] at h00
            by_cases ha : a < w
            · have hpts : pts n C w = pts n C a := by
                ext q
                simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [hweq, wval_gate C j hj, hins, hop]
                simp [GateOp.eval, (by omega : a < n + n + j)]
              have had : Disjoint (support (n + n) C a) (Finset.map (Fin.natAddEmb n) Finset.univ) := by
                refine Finset.disjoint_of_subset_left ?_ hdisj
                rw [hweq]; simpa [operandSupport, (by omega : a < n + n + j)] using operandSupport_subset (m := n + n) hj (w := a) (by rw [hins]; simp)
              have h00' : wval n C a ∅ ∅ = false := by
                simpa [GateOp.eval, (by omega : a < n + n + j)] using h00
              rw [hpts] at hcard hp nonrep ⊢
              exact ih a ha (by omega) had h00' hcard p hp nonrep
            · have hpts : pts n C w = ∅ := by
                ext q
                simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                rw [hweq, wval_gate C j hj, hins, hop]
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
                rw [if_neg (by omega : ¬ a < n + n + j)]
                simp
              rw [hpts] at hcard; simp at hcard
          · rw [hweq, wval_gate C j hj, hins, hop] at h00
            by_cases hab : a < w ∧ b < w
            · have hsp := crossAnd_split hj (hno j hj) hop a b hins
              have hasub : operandSupport (n + n) C j a ⊆ support (n + n) C w := by
                rw [hweq]; exact operandSupport_subset (m := n + n) hj (by rw [hins]; simp)
              have hbsub : operandSupport (n + n) C j b ⊆ support (n + n) C w := by
                rw [hweq]; exact operandSupport_subset (m := n + n) hj (by rw [hins]; simp)
              have ha_lt : a < n + n + j := by omega
              have hb_lt : b < n + n + j := by omega
              have had : Disjoint (support (n + n) C a) (Finset.map (Fin.natAddEmb n) Finset.univ) :=
                Finset.disjoint_of_subset_left (by simpa [operandSupport, ha_lt] using hasub) hdisj
              have hbd : Disjoint (support (n + n) C b) (Finset.map (Fin.natAddEmb n) Finset.univ) :=
                Finset.disjoint_of_subset_left (by simpa [operandSupport, hb_lt] using hbsub) hdisj
              have ha_or_hb_emp : support (n + n) C a = ∅ ∨ support (n + n) C b = ∅ := by
                rcases hsp with (h | h) | ⟨_, h⟩ | ⟨_, h⟩
                · left; simpa [operandSupport, ha_lt] using h
                · right; simpa [operandSupport, hb_lt] using h
                · right
                  have hb_sub_m : support (n + n) C b ⊆ Finset.map (Fin.natAddEmb n) Finset.univ := by
                    simpa [operandSupport, hb_lt] using h
                  ext z; simp only [Finset.notMem_empty, iff_false]; intro hz; exact Finset.disjoint_left.1 hbd hz (hb_sub_m hz)
                · left
                  have ha_sub_m : support (n + n) C a ⊆ Finset.map (Fin.natAddEmb n) Finset.univ := by
                    simpa [operandSupport, ha_lt] using h
                  ext z; simp only [Finset.notMem_empty, iff_false]; intro hz; exact Finset.disjoint_left.1 had hz (ha_sub_m hz)
              have hnonempty : (pts n C w).Nonempty := Finset.card_pos.1 (by omega)
              rcases hnonempty with ⟨q0, hq0⟩
              simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and] at hq0
              rw [hweq, wval_gate C j hj, hins, hop] at hq0
              simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, ha_lt, hb_lt, ↓reduceIte, id_eq] at hq0
              rcases ha_or_hb_emp with hemp | hemp
              · have ha_all : ∀ X' Y', wval n C a X' Y' = true := by
                  intro X' Y'
                  rw [wval_const_of_empty_support (by omega) hemp X' Y', ← wval_const_of_empty_support (by omega) hemp {q0} ∅]
                  exact hq0.1
                have hpts : pts n C w = pts n C b := by
                  ext q
                  simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [hweq, wval_gate C j hj, hins, hop]
                  simp [GateOp.eval, ha_lt, hb_lt, ha_all {q} ∅]
                have hb0 : wval n C b ∅ ∅ = false := by
                  simp [GateOp.eval, ha_lt, hb_lt, ha_all ∅ ∅] at h00; exact h00
                rw [hpts] at hcard hp nonrep ⊢
                exact ih b hab.2 (by omega) hbd hb0 hcard p hp nonrep
              · have hb_all : ∀ X' Y', wval n C b X' Y' = true := by
                  intro X' Y'
                  rw [wval_const_of_empty_support (by omega) hemp X' Y', ← wval_const_of_empty_support (by omega) hemp {q0} ∅]
                  exact hq0.2
                have hpts : pts n C w = pts n C a := by
                  ext q
                  simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [hweq, wval_gate C j hj, hins, hop]
                  simp [GateOp.eval, ha_lt, hb_lt, hb_all {q} ∅]
                have ha0 : wval n C a ∅ ∅ = false := by
                  simp [GateOp.eval, ha_lt, hb_lt, hb_all ∅ ∅] at h00; exact h00
                rw [hpts] at hcard hp nonrep ⊢
                exact ih a hab.1 (by omega) had ha0 hcard p hp nonrep
            · have hpts : pts n C w = ∅ := by
                ext q
                simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                rw [hweq, wval_gate C j hj, hins, hop]
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
                by_cases ha : a < w <;> by_cases hb : b < w
                · exact (hab ⟨ha, hb⟩).elim
                · rw [if_neg (by omega : ¬ b < n + n + j)]; simp
                · rw [if_neg (by omega : ¬ a < n + n + j)]; simp
                · rw [if_neg (by omega : ¬ a < n + n + j)]; simp
              rw [hpts] at hcard; simp at hcard
          · rw [hins] at hlen; simp at hlen
        · rcases hins : C.gates[j].inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l3⟩⟩⟩
          · have hpts : pts n C w = ∅ := by
              ext q
              simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rw [hweq, wval_gate C j hj, hins, hop]
              simp [GateOp.eval]
            rw [hpts] at hcard; simp at hcard
          · rw [hweq, wval_gate C j hj, hins, hop] at h00
            by_cases ha : a < w
            · have hpts : pts n C w = pts n C a := by
                ext q
                simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [hweq, wval_gate C j hj, hins, hop]
                simp [GateOp.eval, (by omega : a < n + n + j)]
              have had : Disjoint (support (n + n) C a) (Finset.map (Fin.natAddEmb n) Finset.univ) := by
                refine Finset.disjoint_of_subset_left ?_ hdisj
                rw [hweq]; simpa [operandSupport, (by omega : a < n + n + j)] using operandSupport_subset (m := n + n) hj (w := a) (by rw [hins]; simp)
              have h00' : wval n C a ∅ ∅ = false := by
                simpa [GateOp.eval, (by omega : a < n + n + j)] using h00
              rw [hpts] at hcard hp nonrep ⊢
              exact ih a ha (by omega) had h00' hcard p hp nonrep
            · have hpts : pts n C w = ∅ := by
                ext q
                simp only [pts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                rw [hweq, wval_gate C j hj, hins, hop]
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
                rw [if_neg (by omega : ¬ a < n + n + j)]
                simp
              rw [hpts] at hcard; simp at hcard
          · set Pa := effPts n C w a
            set Pb := effPts n C w b
            have hpts_union : pts n C w = Pa ∪ Pb := by
              ext q
              dsimp only [Pa, Pb]
              simp only [pts, effPts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hweq, wval_gate C j hj, hins, hop]
              simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, id_eq]
              have ha_iff : a < n + n + j ↔ a < w := by omega
              have hb_iff : b < n + n + j ↔ b < w := by omega
              by_cases ha : a < w <;> by_cases hb : b < w <;>
                simp [GateOp.eval, ha, hb, ha_iff, hb_iff]
            have ha_sub : Pa ⊆ pts n C w := by rw [hpts_union]; exact Finset.subset_union_left
            have hb_sub : Pb ⊆ pts n C w := by rw [hpts_union]; exact Finset.subset_union_right
            have lift_a : ∀ (j' : Fin C.size),
                ((labels n d0 C j').2.2 = 1 ∧ (labels n d0 C j').1 ≠ (labels n d0 C j').2.1 ∧
                  p = (labels n d0 C j').2.1 ∧
                  (labels n d0 C j').1 ∈ Pa ∧ (labels n d0 C j').2.1 ∈ Pa) →
                ∃ j'' : Fin C.size,
                  (labels n d0 C j'').2.2 = 1 ∧ (labels n d0 C j'').1 ≠ (labels n d0 C j'').2.1 ∧
                  p = (labels n d0 C j'').2.1 ∧
                  (labels n d0 C j'').1 ∈ pts n C w ∧ (labels n d0 C j'').2.1 ∈ pts n C w :=
              fun j' ⟨h1, h2, h3, h4, h5⟩ => ⟨j', h1, h2, h3, ha_sub h4, ha_sub h5⟩
            have lift_b : ∀ (j' : Fin C.size),
                ((labels n d0 C j').2.2 = 1 ∧ (labels n d0 C j').1 ≠ (labels n d0 C j').2.1 ∧
                  p = (labels n d0 C j').2.1 ∧
                  (labels n d0 C j').1 ∈ Pb ∧ (labels n d0 C j').2.1 ∈ Pb) →
                ∃ j'' : Fin C.size,
                  (labels n d0 C j'').2.2 = 1 ∧ (labels n d0 C j'').1 ≠ (labels n d0 C j'').2.1 ∧
                  p = (labels n d0 C j'').2.1 ∧
                  (labels n d0 C j'').1 ∈ pts n C w ∧ (labels n d0 C j'').2.1 ∈ pts n C w :=
              fun j' ⟨h1, h2, h3, h4, h5⟩ => ⟨j', h1, h2, h3, hb_sub h4, hb_sub h5⟩
            have split := merge_cases Pa Pb d0 p (by rwa [←hpts_union]) (by rwa [←hpts_union])
            rcases split with caseA|caseB|atRoot
            · obtain ⟨member,ne⟩ := caseA
              have lt : a < w := by
                by_contra h
                simp [Pa,effPts,h] at member
              have eq : Pa = pts n C a := by simp [Pa,effPts,lt]
              have had : Disjoint (support (n+n) C a) (Finset.map (Fin.natAddEmb n) Finset.univ) := by
                refine Finset.disjoint_of_subset_left ?_ hdisj
                rw [hweq]
                simpa [operandSupport,(by omega : a<n+n+j)] using operandSupport_subset (m:=n+n) hj (w:=a) (by rw [hins]; simp)
              have atZero : wval n C a ∅ ∅ = false := by
                rw [hweq,wval_gate C j hj,hins,hop] at h00
                by_contra hc
                have ht := Bool.eq_true_of_not_eq_false hc
                simp [GateOp.eval,(by omega : a<n+n+j),ht] at h00
              rw [eq] at member ne
              obtain ⟨g,cover⟩ := ih a lt (by omega) had atZero (pick_small_card d0 member ne) p member ne
              exact lift_a g (by simpa [eq] using cover)
            · obtain ⟨member,ne⟩ := caseB
              have lt : b < w := by
                by_contra h
                simp [Pb,effPts,h] at member
              have eq : Pb = pts n C b := by simp [Pb,effPts,lt]
              have hbd : Disjoint (support (n+n) C b) (Finset.map (Fin.natAddEmb n) Finset.univ) := by
                refine Finset.disjoint_of_subset_left ?_ hdisj
                rw [hweq]
                simpa [operandSupport,(by omega : b<n+n+j)] using operandSupport_subset (m:=n+n) hj (w:=b) (by rw [hins]; simp)
              have atZero : wval n C b ∅ ∅ = false := by
                rw [hweq,wval_gate C j hj,hins,hop] at h00
                by_contra hc
                have ht := Bool.eq_true_of_not_eq_false hc
                simp [GateOp.eval,(by omega : b<n+n+j),ht] at h00
              rw [eq] at member ne
              obtain ⟨g,cover⟩ := ih b lt (by omega) hbd atZero (pick_small_card d0 member ne) p member ne
              exact lift_b g (by simpa [eq] using cover)
            · refine ⟨⟨j,hj⟩,?_⟩
              have eq : labels n d0 C ⟨j,hj⟩ = (pick (Pa ∪ Pb) d0,
                  max (pick Pa d0) (pick Pb d0),1) := by
                dsimp only [labels]
                rw [hop,hins]
                simp only [←hweq,ite_eq_left hdisj,Pa,Pb]
              rw [eq]
              change _ = _ ∧ pick (Pa ∪ Pb) d0 ≠ _ ∧ p = _ ∧ pick (Pa ∪ Pb) d0 ∈ _ ∧ _ ∈ _
              rw [←atRoot,←hpts_union]
              exact ⟨rfl,nonrep.symm,rfl,pick_mem ⟨_,hp⟩ _,hp⟩
          · rw [hins] at hlen; simp at hlen

lemma rep_line {n : ℕ} {d0 : Fin n} {C : Circuit} (hmono : Monotone2 C)
    (hno : ∀ j < C.gates.length, ¬ IsCrossAnd (n + n) (Finset.map (Fin.natAddEmb n) Finset.univ) C j) :
    ∀ w < n + n + C.gates.length,
      support (n + n) C w ⊆ Finset.map (Fin.natAddEmb n) Finset.univ →
      wval n C w ∅ ∅ = false →
      2 ≤ (lns n C w).card →
      ∀ l ∈ lns n C w, l ≠ pick (lns n C w) d0 → ∃ j : Fin C.size,
        (labels n d0 C j).2.2 = 2 ∧
        (labels n d0 C j).1 ≠ (labels n d0 C j).2.1 ∧
        l = (labels n d0 C j).2.1 ∧
        (labels n d0 C j).1 ∈ lns n C w ∧
        (labels n d0 C j).2.1 ∈ lns n C w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hsub h00 hcard l hl nonrep
    have hnot_disj : ¬ Disjoint (support (n + n) C w) (Finset.map (Fin.natAddEmb n) Finset.univ) := by
      intro hd
      have hemp : support (n + n) C w = ∅ := by
        ext z; simp only [Finset.notMem_empty, iff_false]; intro hz; exact Finset.disjoint_left.1 hd hz (hsub hz)
      have hlns_emp : lns n C w = ∅ := by
        ext q
        simp only [lns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rw [wval_const_of_empty_support hw hemp ∅ {q}, h00]
        simp
      rw [hlns_emp] at hcard; simp at hcard
    by_cases hw1 : w < n
    · have hk : Fin.castAdd n ⟨w, hw1⟩ ∈ support (n + n) C w := by
        rw [support_input (n + n) C w (by omega)]; simp [Fin.ext_iff]
      exact (fin_castAdd_not_mem_M ⟨w, hw1⟩ (hsub hk)).elim
    · by_cases hw2 : w < n + n
      · have hsub' : lns n C w ⊆ {⟨w - n, by omega⟩} := by
          intro q hq
          simp only [lns, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          rw [wval_lt_in C w hw2, incidenceInput_getD_right _ _ _ (by omega) hw2] at hq
          simp only [decide_eq_true_eq, Finset.mem_singleton] at hq ⊢
          exact Fin.ext (Fin.val_eq_of_eq hq).symm
        have hc1 : (lns n C w).card ≤ 1 := le_trans (Finset.card_le_card hsub') (by simp)
        omega
      · set j := w - (n + n)
        have hj : j < C.gates.length := by omega
        have hweq : w = n + n + j := by omega
        have hgj := hmono C.gates[j] (List.getElem_mem hj)
        rcases hgj with ⟨hop, hlen⟩
        rcases hop with hop | hop
        · rcases hins : C.gates[j].inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l3⟩⟩⟩
          · rw [hweq, wval_gate C j hj, hins, hop] at h00; cases h00
          · rw [hweq, wval_gate C j hj, hins, hop] at h00
            by_cases ha : a < w
            · have hlns : lns n C w = lns n C a := by
                ext q
                simp only [lns, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [hweq, wval_gate C j hj, hins, hop]
                simp [GateOp.eval, (by omega : a < n + n + j)]
              have hasub : support (n + n) C a ⊆ Finset.map (Fin.natAddEmb n) Finset.univ := by
                refine Finset.Subset.trans ?_ hsub
                rw [hweq]; simpa [operandSupport, (by omega : a < n + n + j)] using operandSupport_subset (m := n + n) hj (w := a) (by rw [hins]; simp)
              have h00' : wval n C a ∅ ∅ = false := by
                simpa [GateOp.eval, (by omega : a < n + n + j)] using h00
              rw [hlns] at hcard hl nonrep ⊢
              exact ih a ha (by omega) hasub h00' hcard l hl nonrep
            · have hlns : lns n C w = ∅ := by
                ext q
                simp only [lns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                rw [hweq, wval_gate C j hj, hins, hop]
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
                rw [if_neg (by omega : ¬ a < n + n + j)]
                simp
              rw [hlns] at hcard; simp at hcard
          · rw [hweq, wval_gate C j hj, hins, hop] at h00
            by_cases hab : a < w ∧ b < w
            · have hsp := crossAnd_split hj (hno j hj) hop a b hins
              have ha_lt : a < n + n + j := by omega
              have hb_lt : b < n + n + j := by omega
              have hasub : support (n + n) C a ⊆ Finset.map (Fin.natAddEmb n) Finset.univ := by
                refine Finset.Subset.trans ?_ hsub
                rw [hweq]; simpa [operandSupport, ha_lt] using operandSupport_subset (m := n + n) hj (w := a) (by rw [hins]; simp)
              have hbsub : support (n + n) C b ⊆ Finset.map (Fin.natAddEmb n) Finset.univ := by
                refine Finset.Subset.trans ?_ hsub
                rw [hweq]; simpa [operandSupport, hb_lt] using operandSupport_subset (m := n + n) hj (w := b) (by rw [hins]; simp)
              have ha_or_hb_emp : support (n + n) C a = ∅ ∨ support (n + n) C b = ∅ := by
                rcases hsp with (h | h) | ⟨h, _⟩ | ⟨h, _⟩
                · left; simpa [operandSupport, ha_lt] using h
                · right; simpa [operandSupport, hb_lt] using h
                · left
                  have ha_disj_m : Disjoint (support (n + n) C a) (Finset.map (Fin.natAddEmb n) Finset.univ) := by
                    simpa [operandSupport, ha_lt] using h
                  ext z; simp only [Finset.notMem_empty, iff_false]; intro hz; exact Finset.disjoint_left.1 ha_disj_m hz (hasub hz)
                · right
                  have hb_disj_m : Disjoint (support (n + n) C b) (Finset.map (Fin.natAddEmb n) Finset.univ) := by
                    simpa [operandSupport, hb_lt] using h
                  ext z; simp only [Finset.notMem_empty, iff_false]; intro hz; exact Finset.disjoint_left.1 hb_disj_m hz (hbsub hz)
              have hnonempty : (lns n C w).Nonempty := Finset.card_pos.1 (by omega)
              rcases hnonempty with ⟨q0, hq0⟩
              simp only [lns, Finset.mem_filter, Finset.mem_univ, true_and] at hq0
              rw [hweq, wval_gate C j hj, hins, hop] at hq0
              simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, ha_lt, hb_lt, ↓reduceIte, id_eq] at hq0
              rcases ha_or_hb_emp with hemp | hemp
              · have ha_all : ∀ X' Y', wval n C a X' Y' = true := by
                  intro X' Y'
                  rw [wval_const_of_empty_support (by omega) hemp X' Y', ← wval_const_of_empty_support (by omega) hemp ∅ {q0}]
                  exact hq0.1
                have hlns : lns n C w = lns n C b := by
                  ext q
                  simp only [lns, Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [hweq, wval_gate C j hj, hins, hop]
                  simp [GateOp.eval, ha_lt, hb_lt, ha_all ∅ {q}]
                have hb0 : wval n C b ∅ ∅ = false := by
                  simp [GateOp.eval, ha_lt, hb_lt, ha_all ∅ ∅] at h00; exact h00
                rw [hlns] at hcard hl nonrep ⊢
                exact ih b hab.2 (by omega) hbsub hb0 hcard l hl nonrep
              · have hb_all : ∀ X' Y', wval n C b X' Y' = true := by
                  intro X' Y'
                  rw [wval_const_of_empty_support (by omega) hemp X' Y', ← wval_const_of_empty_support (by omega) hemp ∅ {q0}]
                  exact hq0.2
                have hlns : lns n C w = lns n C a := by
                  ext q
                  simp only [lns, Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [hweq, wval_gate C j hj, hins, hop]
                  simp [GateOp.eval, ha_lt, hb_lt, hb_all ∅ {q}]
                have ha0 : wval n C a ∅ ∅ = false := by
                  simp [GateOp.eval, ha_lt, hb_lt, hb_all ∅ ∅] at h00; exact h00
                rw [hlns] at hcard hl nonrep ⊢
                exact ih a hab.1 (by omega) hasub ha0 hcard l hl nonrep
            · have hlns : lns n C w = ∅ := by
                ext q
                simp only [lns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                rw [hweq, wval_gate C j hj, hins, hop]
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
                by_cases ha : a < w <;> by_cases hb : b < w
                · exact (hab ⟨ha, hb⟩).elim
                · rw [if_neg (by omega : ¬ b < n + n + j)]; simp
                · rw [if_neg (by omega : ¬ a < n + n + j)]; simp
                · rw [if_neg (by omega : ¬ a < n + n + j)]; simp
              rw [hlns] at hcard; simp at hcard
          · rw [hins] at hlen; simp at hlen
        · rcases hins : C.gates[j].inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l3⟩⟩⟩
          · have hlns : lns n C w = ∅ := by
              ext q
              simp only [lns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
              rw [hweq, wval_gate C j hj, hins, hop]
              simp [GateOp.eval]
            rw [hlns] at hcard; simp at hcard
          · rw [hweq, wval_gate C j hj, hins, hop] at h00
            by_cases ha : a < w
            · have hlns : lns n C w = lns n C a := by
                ext q
                simp only [lns, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [hweq, wval_gate C j hj, hins, hop]
                simp [GateOp.eval, (by omega : a < n + n + j)]
              have hasub : support (n + n) C a ⊆ Finset.map (Fin.natAddEmb n) Finset.univ := by
                refine Finset.Subset.trans ?_ hsub
                rw [hweq]; simpa [operandSupport, (by omega : a < n + n + j)] using operandSupport_subset (m := n + n) hj (w := a) (by rw [hins]; simp)
              have h00' : wval n C a ∅ ∅ = false := by
                simpa [GateOp.eval, (by omega : a < n + n + j)] using h00
              rw [hlns] at hcard hl nonrep ⊢
              exact ih a ha (by omega) hasub h00' hcard l hl nonrep
            · have hlns : lns n C w = ∅ := by
                ext q
                simp only [lns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                rw [hweq, wval_gate C j hj, hins, hop]
                simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq]
                rw [if_neg (by omega : ¬ a < n + n + j)]
                simp
              rw [hlns] at hcard; simp at hcard
          · set La := effLns n C w a
            set Lb := effLns n C w b
            have hlns_union : lns n C w = La ∪ Lb := by
              ext q
              dsimp only [La, Lb]
              simp only [lns, effLns, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hweq, wval_gate C j hj, hins, hop]
              simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, id_eq]
              have ha_iff : a < n + n + j ↔ a < w := by omega
              have hb_iff : b < n + n + j ↔ b < w := by omega
              by_cases ha : a < w <;> by_cases hb : b < w <;>
                simp [GateOp.eval, ha, hb, ha_iff, hb_iff]
            have ha_sub : La ⊆ lns n C w := by rw [hlns_union]; exact Finset.subset_union_left
            have hb_sub : Lb ⊆ lns n C w := by rw [hlns_union]; exact Finset.subset_union_right
            have lift_a : ∀ (j' : Fin C.size),
                ((labels n d0 C j').2.2 = 2 ∧ (labels n d0 C j').1 ≠ (labels n d0 C j').2.1 ∧
                  l = (labels n d0 C j').2.1 ∧
                  (labels n d0 C j').1 ∈ La ∧ (labels n d0 C j').2.1 ∈ La) →
                ∃ j'' : Fin C.size,
                  (labels n d0 C j'').2.2 = 2 ∧ (labels n d0 C j'').1 ≠ (labels n d0 C j'').2.1 ∧
                  l = (labels n d0 C j'').2.1 ∧
                  (labels n d0 C j'').1 ∈ lns n C w ∧ (labels n d0 C j'').2.1 ∈ lns n C w :=
              fun j' ⟨h1, h2, h3, h4, h5⟩ => ⟨j', h1, h2, h3, ha_sub h4, ha_sub h5⟩
            have lift_b : ∀ (j' : Fin C.size),
                ((labels n d0 C j').2.2 = 2 ∧ (labels n d0 C j').1 ≠ (labels n d0 C j').2.1 ∧
                  l = (labels n d0 C j').2.1 ∧
                  (labels n d0 C j').1 ∈ Lb ∧ (labels n d0 C j').2.1 ∈ Lb) →
                ∃ j'' : Fin C.size,
                  (labels n d0 C j'').2.2 = 2 ∧ (labels n d0 C j'').1 ≠ (labels n d0 C j'').2.1 ∧
                  l = (labels n d0 C j'').2.1 ∧
                  (labels n d0 C j'').1 ∈ lns n C w ∧ (labels n d0 C j'').2.1 ∈ lns n C w :=
              fun j' ⟨h1, h2, h3, h4, h5⟩ => ⟨j', h1, h2, h3, hb_sub h4, hb_sub h5⟩
            have split := merge_cases La Lb d0 l (by rwa [←hlns_union]) (by rwa [←hlns_union])
            rcases split with caseA|caseB|atRoot
            · obtain ⟨member,ne⟩ := caseA
              have lt : a < w := by
                by_contra h
                simp [La,effLns,h] at member
              have eq : La = lns n C a := by simp [La,effLns,lt]
              have hasub : support (n+n) C a ⊆ Finset.map (Fin.natAddEmb n) Finset.univ := by
                refine Finset.Subset.trans ?_ hsub
                rw [hweq]
                simpa [operandSupport,(by omega : a<n+n+j)] using operandSupport_subset (m:=n+n) hj (w:=a) (by rw [hins]; simp)
              have atZero : wval n C a ∅ ∅ = false := by
                rw [hweq,wval_gate C j hj,hins,hop] at h00
                by_contra hc
                have ht := Bool.eq_true_of_not_eq_false hc
                simp [GateOp.eval,(by omega : a<n+n+j),ht] at h00
              rw [eq] at member ne
              obtain ⟨g,cover⟩ := ih a lt (by omega) hasub atZero (pick_small_card d0 member ne) l member ne
              exact lift_a g (by simpa [eq] using cover)
            · obtain ⟨member,ne⟩ := caseB
              have lt : b < w := by
                by_contra h
                simp [Lb,effLns,h] at member
              have eq : Lb = lns n C b := by simp [Lb,effLns,lt]
              have hbsub : support (n+n) C b ⊆ Finset.map (Fin.natAddEmb n) Finset.univ := by
                refine Finset.Subset.trans ?_ hsub
                rw [hweq]
                simpa [operandSupport,(by omega : b<n+n+j)] using operandSupport_subset (m:=n+n) hj (w:=b) (by rw [hins]; simp)
              have atZero : wval n C b ∅ ∅ = false := by
                rw [hweq,wval_gate C j hj,hins,hop] at h00
                by_contra hc
                have ht := Bool.eq_true_of_not_eq_false hc
                simp [GateOp.eval,(by omega : b<n+n+j),ht] at h00
              rw [eq] at member ne
              obtain ⟨g,cover⟩ := ih b lt (by omega) hbsub atZero (pick_small_card d0 member ne) l member ne
              exact lift_b g (by simpa [eq] using cover)
            · refine ⟨⟨j,hj⟩,?_⟩
              have eq : labels n d0 C ⟨j,hj⟩ = (pick (La ∪ Lb) d0,
                  max (pick La d0) (pick Lb d0),2) := by
                dsimp only [labels]
                rw [hop,hins]
                simp only [←hweq,ite_eq_right hnot_disj,ite_eq_left hsub,La,Lb]
              rw [eq]
              change _ = _ ∧ pick (La ∪ Lb) d0 ≠ _ ∧ l = _ ∧ pick (La ∪ Lb) d0 ∈ _ ∧ _ ∈ _
              rw [←atRoot,←hlns_union]
              exact ⟨rfl,nonrep.symm,rfl,pick_mem ⟨_,hl⟩ _,hl⟩
          · rw [hins] at hlen; simp at hlen

end PlaneStars8433.Sharp

namespace PlaneStars8433.Sharp
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.GenericRejection PEqualNP.SyntacticMultilinear PEqualNP.CrossAnd PEqualNP.Outside.L_meta_4592
lemma oriented_below {n : ℕ} {d0 : Fin n} (S : Fin n → Finset (Fin n)) {C : Circuit} (hmono : Monotone2 C)
    (hno : ∀ j < C.gates.length, ¬ IsCrossAnd (n + n) (Finset.map (Fin.natAddEmb n) Finset.univ) C j) :
    ∀ w < n + n + C.gates.length,
      (∀ X Y : Finset (Fin n), wval n C w X Y = true → incidenceFun S X Y = true) →
      ∀ p l : Fin n, wval n C w {p} {l} = true →
        ∃ j : Fin C.size,
          ((labels n d0 C j).2.2 = 0 ∧ p = (labels n d0 C j).1 ∧ l = (labels n d0 C j).2.1) ∨
          ((labels n d0 C j).2.2 = 1 ∧ (labels n d0 C j).1 ≠ (labels n d0 C j).2.1 ∧
            p = (labels n d0 C j).2.1 ∧
            (labels n d0 C j).1 ∈ S l ∧ (labels n d0 C j).2.1 ∈ S l) ∨
          ((labels n d0 C j).2.2 = 2 ∧ (labels n d0 C j).1 ≠ (labels n d0 C j).2.1 ∧
            l = (labels n d0 C j).2.1 ∧
            p ∈ S (labels n d0 C j).1 ∧ p ∈ S (labels n d0 C j).2.1) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw hbelow p l hpl
    by_cases hw1 : w < n
    · let p0 : Fin n := ⟨w, hw1⟩
      have hbad : wval n C w {p0} ∅ = true := by
        rw [wval_lt_in C w (by omega), incidenceInput_getD_left {p0} ∅ w hw1]
        simp [p0]
      have hinc := hbelow {p0} ∅ hbad
      unfold PEqualNP.GenericRejection.incidenceFun at hinc
      simp only [decide_eq_true_eq, Finset.notMem_empty, false_and, exists_false, and_false] at hinc
    · by_cases hw2 : w < n + n
      · let l0 : Fin n := ⟨w - n, by omega⟩
        have hbad : wval n C w ∅ {l0} = true := by
          rw [wval_lt_in C w hw2, incidenceInput_getD_right ∅ {l0} w (by omega) hw2]
          simp [l0]
        have hinc := hbelow ∅ {l0} hbad
        unfold PEqualNP.GenericRejection.incidenceFun at hinc
        simp only [decide_eq_true_eq, Finset.notMem_empty, false_and, exists_false] at hinc
      · set j := w - (n + n)
        have hj : j < C.gates.length := by omega
        have hweq : w = n + n + j := by omega
        have hgj := hmono C.gates[j] (List.getElem_mem hj)
        rcases hgj with ⟨hop, hlen⟩
        rcases hop with hop | hop
        · rcases hins : C.gates[j].inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l3⟩⟩⟩
          · have hbad : wval n C w ∅ ∅ = true := by rw [hweq, wval_gate C j hj, hins, hop]; rfl
            have hinc := hbelow ∅ ∅ hbad
            unfold PEqualNP.GenericRejection.incidenceFun at hinc
            simp only [decide_eq_true_eq, Finset.notMem_empty, false_and, exists_false] at hinc
          · rw [hweq, wval_gate C j hj, hins, hop] at hpl
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, id_eq] at hpl
            split_ifs at hpl with ha
            · apply ih a (by omega) (by omega) _ p l hpl
              intro X Y hXY
              apply hbelow X Y
              rw [hweq, wval_gate C j hj, hins, hop]
              simp [GateOp.eval, ha, hXY]
          · rw [hweq, wval_gate C j hj, hins, hop] at hpl
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, id_eq] at hpl
            split_ifs at hpl with ha hb
            · have hsp := crossAnd_split hj (hno j hj) hop a b hins
              have handle_emp_a : support (n + n) C a = ∅ → _ := fun hemp => by
                have ha_all : ∀ X' Y', wval n C a X' Y' = true := by
                  intro X' Y'
                  rw [wval_const_of_empty_support (by omega) hemp X' Y', ← wval_const_of_empty_support (by omega) hemp {p} {l}]
                  exact hpl.1
                apply ih b (by omega) (by omega) _ p l hpl.2
                intro X Y hXY
                apply hbelow X Y
                rw [hweq, wval_gate C j hj, hins, hop]
                simp [GateOp.eval, ha, hb, ha_all X Y, hXY]
              have handle_emp_b : support (n + n) C b = ∅ → _ := fun hemp => by
                have hb_all : ∀ X' Y', wval n C b X' Y' = true := by
                  intro X' Y'
                  rw [wval_const_of_empty_support (by omega) hemp X' Y', ← wval_const_of_empty_support (by omega) hemp {p} {l}]
                  exact hpl.2
                apply ih a (by omega) (by omega) _ p l hpl.1
                intro X Y hXY
                apply hbelow X Y
                rw [hweq, wval_gate C j hj, hins, hop]
                simp [GateOp.eval, ha, hb, hb_all X Y, hXY]
              have handle_pure : ∀ (u v : ℕ), u < w → v < w →
                  Disjoint (support (n + n) C u) (Finset.map (Fin.natAddEmb n) Finset.univ) →
                  support (n + n) C v ⊆ Finset.map (Fin.natAddEmb n) Finset.univ →
                  wval n C u {p} {l} = true → wval n C v {p} {l} = true →
                  (∀ X Y, wval n C u X Y = true → wval n C v X Y = true → wval n C w X Y = true) →
                  ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
                  ∃ j' : Fin C.size,
                    ((labels n d0 C j').2.2 = 0 ∧ p = (labels n d0 C j').1 ∧ l = (labels n d0 C j').2.1) ∨
                    ((labels n d0 C j').2.2 = 1 ∧ (labels n d0 C j').1 ≠ (labels n d0 C j').2.1 ∧
                      p = (labels n d0 C j').2.1 ∧
                      (labels n d0 C j').1 ∈ S l ∧ (labels n d0 C j').2.1 ∈ S l) ∨
                    ((labels n d0 C j').2.2 = 2 ∧ (labels n d0 C j').1 ≠ (labels n d0 C j').2.1 ∧
                      l = (labels n d0 C j').2.1 ∧
                      p ∈ S (labels n d0 C j').1 ∧ p ∈ S (labels n d0 C j').2.1) := by
                intro u v hu hv hud hvsub hupl hvpl hcomb huv
                have hu0 : wval n C u ∅ ∅ = false := by
                  by_contra hnc
                  have hut : wval n C u ∅ ∅ = true := Bool.eq_true_of_not_eq_false hnc
                  have hul : wval n C u ∅ {l} = true := wval_mono hmono (Finset.Subset.refl ∅) (Finset.empty_subset {l}) u hut
                  have hv_empty_l : wval n C v ∅ {l} = true := by
                    rw [← hvpl]
                    refine wval_eq_of_support v (by omega) ∅ {l} {p} {l} ?_
                    intro k hk
                    refine ⟨fun p0 hp0 => (fin_castAdd_not_mem_M p0 (by rw [hp0]; exact hvsub hk)).elim, fun l0 _ => Iff.rfl⟩
                  have hinc := hbelow ∅ {l} (hcomb ∅ {l} hul hv_empty_l)
                  unfold PEqualNP.GenericRejection.incidenceFun at hinc
                  simp only [decide_eq_true_eq, Finset.notMem_empty, false_and, exists_false] at hinc
                have hv0 : wval n C v ∅ ∅ = false := by
                  by_contra hnc
                  have hvt : wval n C v ∅ ∅ = true := Bool.eq_true_of_not_eq_false hnc
                  have hvp : wval n C v {p} ∅ = true := wval_mono hmono (Finset.empty_subset {p}) (Finset.Subset.refl ∅) v hvt
                  have hu_p_empty : wval n C u {p} ∅ = true := by
                    rw [← hupl]
                    refine wval_eq_of_support u (by omega) {p} ∅ {p} {l} ?_
                    intro k hk
                    refine ⟨fun p0 _ => Iff.rfl, fun l0 hl0 => (Finset.disjoint_left.1 hud hk (by rw [← hl0]; exact fin_natAdd_mem_M l0)).elim⟩
                  have hinc := hbelow {p} ∅ (hcomb {p} ∅ hu_p_empty hvp)
                  unfold PEqualNP.GenericRejection.incidenceFun at hinc
                  simp only [decide_eq_true_eq, Finset.notMem_empty, false_and, and_false, exists_false] at hinc
                have hpu := (pure_point_class hmono hno u (by omega) hud hu0 {p} {l}).1 hupl
                have hpv := (pure_line_class hmono hno v (by omega) hvsub hv0 {p} {l}).1 hvpl
                rcases hpu with ⟨p', hp', hpu'⟩
                rw [Finset.mem_singleton] at hp'
                rw [hp'] at hpu'
                rcases hpv with ⟨l', hl', hpv'⟩
                rw [Finset.mem_singleton] at hl'
                rw [hl'] at hpv'
                have hprod : ∀ x ∈ pts n C u, ∀ y ∈ lns n C v, x ∈ S y := by
                  intro x hx y hy
                  have hux := (pure_point_class hmono hno u (by omega) hud hu0 {x} {y}).2 ⟨x, Finset.mem_singleton_self x, hx⟩
                  have hvy := (pure_line_class hmono hno v (by omega) hvsub hv0 {x} {y}).2 ⟨y, Finset.mem_singleton_self y, hy⟩
                  have hinc := hbelow {x} {y} (hcomb {x} {y} hux hvy)
                  simpa [incidenceFun] using hinc
                by_cases pn : p ≠ pick (pts n C u) d0
                · obtain ⟨g,h1,h2,h3,h4,h5⟩ := rep_point hmono hno u (by omega) hud hu0
                    (pick_small_card d0 hpu' pn) p hpu' pn
                  exact ⟨g,Or.inr (Or.inl ⟨h1,h2,h3,hprod _ h4 l hpv',hprod _ h5 l hpv'⟩)⟩
                by_cases ln : l ≠ pick (lns n C v) d0
                · obtain ⟨g,h1,h2,h3,h4,h5⟩ := rep_line hmono hno v (by omega) hvsub hv0
                    (pick_small_card d0 hpv' ln) l hpv' ln
                  exact ⟨g,Or.inr (Or.inr ⟨h1,h2,h3,hprod p hpu' _ h4,hprod p hpu' _ h5⟩)⟩
                push Not at pn ln
                refine ⟨⟨j,hj⟩,Or.inl ?_⟩
                rcases huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
                · dsimp only [labels]
                  rw [hop,hins]; simp [hud,hvsub,pn,ln]
                · have notOrder : ¬(Disjoint (support (n+n) C v) (Finset.map (Fin.natAddEmb n) Finset.univ) ∧
                      support (n+n) C u ⊆ Finset.map (Fin.natAddEmb n) Finset.univ) := by
                    rintro ⟨_,onlyLines⟩
                    have empty : support (n+n) C u = ∅ := by
                      apply Finset.eq_empty_iff_forall_notMem.mpr
                      exact fun z hz => Finset.disjoint_left.mp hud hz (onlyLines hz)
                    have true0 := wval_const_of_empty_support (by omega) empty {p} {l}
                    rw [hupl,hu0] at true0
                    contradiction
                  dsimp only [labels]
                  rw [hop,hins]; simp [notOrder,pn,ln]
              rcases hsp with (he | he) | ⟨had, hbsub⟩ | ⟨hbd, hasub⟩
              · exact handle_emp_a (by simpa [operandSupport, ha] using he)
              · exact handle_emp_b (by simpa [operandSupport, hb] using he)
              · exact handle_pure a b (by omega) (by omega) (by simpa [operandSupport, ha] using had)
                  (by simpa [operandSupport, hb] using hbsub) hpl.1 hpl.2
                  (fun X Y hx hy => by rw [hweq, wval_gate C j hj, hins, hop]; simp [GateOp.eval, ha, hb, hx, hy])
                  (Or.inl ⟨rfl, rfl⟩)
              · exact handle_pure b a (by omega) (by omega) (by simpa [operandSupport, hb] using hbd)
                  (by simpa [operandSupport, ha] using hasub) hpl.2 hpl.1
                  (fun X Y hx hy => by rw [hweq, wval_gate C j hj, hins, hop]; simp [GateOp.eval, ha, hb, hx, hy])
                  (Or.inr ⟨rfl, rfl⟩)
            · exact hpl.2.elim
            · exact hpl.1.elim
            · exact hpl.1.elim
          · rw [hins] at hlen; simp at hlen
        · rcases hins : C.gates[j].inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, l3⟩⟩⟩
          · rw [hweq, wval_gate C j hj, hins, hop] at hpl; cases hpl
          · rw [hweq, wval_gate C j hj, hins, hop] at hpl
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, id_eq] at hpl
            split_ifs at hpl with ha
            · apply ih a (by omega) (by omega) _ p l hpl
              intro X Y hXY
              apply hbelow X Y
              rw [hweq, wval_gate C j hj, hins, hop]
              simp [GateOp.eval, ha, hXY]
          · rw [hweq, wval_gate C j hj, hins, hop] at hpl
            simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, id_eq] at hpl
            rcases hpl with h1 | h2
            · split_ifs at h1 with ha
              apply ih a (by omega) (by omega) _ p l h1
              intro X Y hXY
              apply hbelow X Y
              rw [hweq, wval_gate C j hj, hins, hop]
              simp [GateOp.eval, ha, hXY]
            · split_ifs at h2 with hb
              apply ih b (by omega) (by omega) _ p l h2
              intro X Y hXY
              apply hbelow X Y
              rw [hweq, wval_gate C j hj, hins, hop]
              simp [GateOp.eval, hb, hXY]
          · rw [hins] at hlen; simp at hlen

theorem oriented_labels : ∀ (x1 : ℕ) (x2 : Fin x1 → Finset (Fin x1)) (x3 : PEqualNP.CircuitLowerBounds.Circuit), (0 : ℕ) < x1 → PEqualNP.MetaComplexity.Monotone2 x3 → PEqualNP.GenericRejection.ComputesIncidence x2 x3 → PEqualNP.CrossAnd.crossCount (x1 + x1) (Finset.map (Fin.natAddEmb x1) Finset.univ) x3 = (0 : ℕ) → ∃ (x8 : Fin x3.size → Fin x1) (x9 : Fin x3.size → Fin x1) (x10 : Fin x3.size → Fin (3 : ℕ)), ∀ (x11 x12 : Fin x1), x11 ∈ x2 x12 → ∃ (x14 : Fin x3.size), x10 x14 = (0 : Fin (3 : ℕ)) ∧ x11 = x8 x14 ∧ x12 = x9 x14 ∨ x10 x14 = (1 : Fin (3 : ℕ)) ∧ x8 x14 ≠ x9 x14 ∧ x11 = x9 x14 ∧ x8 x14 ∈ x2 x12 ∧ x9 x14 ∈ x2 x12 ∨ x10 x14 = (2 : Fin (3 : ℕ)) ∧ x8 x14 ≠ x9 x14 ∧ x12 = x9 x14 ∧ x11 ∈ x2 (x8 x14) ∧ x11 ∈ x2 (x9 x14) := by
  intro n S C hx1 hmono hcomp hcross
  have hno : ∀ j < C.gates.length, ¬ PEqualNP.CrossAnd.IsCrossAnd (n + n) (Finset.map (Fin.natAddEmb n) Finset.univ) C j := by
    intro j hj hc
    have hmem : j ∈ (Finset.range C.gates.length).filter (fun j => PEqualNP.CrossAnd.IsCrossAnd (n + n) (Finset.map (Fin.natAddEmb n) Finset.univ) C j) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hc⟩
    have hpos : 0 < PEqualNP.CrossAnd.crossCount (n + n) (Finset.map (Fin.natAddEmb n) Finset.univ) C :=
      Finset.card_pos.2 ⟨j, hmem⟩
    omega
  let d0 : Fin n := ⟨0, hx1⟩
  refine ⟨fun j => (labels n d0 C j).1,
    fun j => (labels n d0 C j).2.1,
    fun j => (labels n d0 C j).2.2, ?_⟩
  intro p l hpl
  have hev : PEqualNP.Outside.L_meta_4592.wval n C C.output {p} {l} = true := by
    change C.eval (PEqualNP.GenericRejection.incidenceInput {p} {l}) = true
    rw [hcomp {p} {l}]
    exact decide_eq_true ⟨p, Finset.mem_singleton_self p, l, Finset.mem_singleton_self l, hpl⟩
  have hout : C.output < n + n + C.gates.length := by
    by_contra hno_out
    have hf := PEqualNP.Outside.L_meta_4592.wval_ge_end C C.output (Nat.le_of_not_lt hno_out) {p} {l}
    rw [hev] at hf
    cases hf
  have hbelow : ∀ X Y : Finset (Fin n),
      PEqualNP.Outside.L_meta_4592.wval n C C.output X Y = true →
      PEqualNP.GenericRejection.incidenceFun S X Y = true := by
    intro X Y hXY
    have hce : C.eval (PEqualNP.GenericRejection.incidenceInput X Y) = true := hXY
    rw [hcomp X Y] at hce
    exact hce
  exact oriented_below S hmono hno C.output hout hbelow p l hev

theorem sharp_zero {N : Nat} (S : Fin N → Finset (Fin N)) (C : Circuit)
    (hn : 0 < N)
    (thin : ∀ l m : Fin N, l≠m → (S l ∩ S m).card ≤ 1)
    (mono : Monotone2 C) (comp : ComputesIncidence S C)
    (zero : crossCount (N+N) (Finset.univ.map (Fin.natAddEmb N)) C = 0) :
    (edgesOf S).card ≤ C.size := by
  classical
  -- Two named points determine at most one line, and two named lines meet in at most one point.
  let lineOf (a b : Fin N) :=
    if e : ∃ l, a ∈ S l ∧ b ∈ S l then e.choose else a
  let pointOf (a b : Fin N) :=
    if e : ∃ p, p ∈ S a ∧ p ∈ S b then e.choose else a
  have joinHit {a b l : Fin N} (ab : a≠b) (ha : a ∈ S l) (hb : b ∈ S l) : lineOf a b = l := by
    have e : ∃ l, a ∈ S l ∧ b ∈ S l := ⟨l,ha,hb⟩
    rw [show lineOf a b = e.choose from dite_eq_left e]
    by_contra ne
    exact ab (Finset.card_le_one.mp (thin e.choose l ne)
      a (Finset.mem_inter.mpr ⟨e.choose_spec.1,ha⟩)
      b (Finset.mem_inter.mpr ⟨e.choose_spec.2,hb⟩))
  have meetHit {a b p : Fin N} (ab : a≠b) (ha : p ∈ S a) (hb : p ∈ S b) : pointOf a b = p := by
    have e : ∃ p, p ∈ S a ∧ p ∈ S b := ⟨p,ha,hb⟩
    rw [show pointOf a b = e.choose from dite_eq_left e]
    exact Finset.card_le_one.mp (thin a b ab) _ (Finset.mem_inter.mpr e.choose_spec)
      _ (Finset.mem_inter.mpr ⟨ha,hb⟩)

  obtain ⟨a,b,t,cover⟩ := oriented_labels N S C hn mono comp zero
  let charge (g : Fin C.size) : Fin N × Fin N :=
    if t g=0 then (a g,b g) else if t g=1 then (b g,lineOf (a g) (b g))
    else (pointOf (a g) (b g),b g)
  have covered : edgesOf S ⊆ Finset.univ.image charge := by
    rintro ⟨p,l⟩ he
    obtain ⟨g,h|h|h⟩ := cover p l ((edge_mem S p l).mp he)
    · obtain ⟨code,rfl,rfl⟩ := h
      exact Finset.mem_image.mpr ⟨g,Finset.mem_univ _,by simp [charge,code]⟩
    · obtain ⟨code,ne,rfl,ha,hb⟩ := h
      exact Finset.mem_image.mpr ⟨g,Finset.mem_univ _,by simp [charge,code,joinHit ne ha hb]⟩
    · obtain ⟨code,ne,rfl,ha,hb⟩ := h
      exact Finset.mem_image.mpr ⟨g,Finset.mem_univ _,by simp [charge,code,meetHit ne ha hb]⟩
  exact (Finset.card_le_card covered).trans (Finset.card_image_le.trans (by simp))

end PlaneStars8433.Sharp

namespace PlaneStars8433.Sharp
open PlaneStars8433.Weights
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection
open PEqualNP.Outside.L_meta_8433_pinning
theorem sharp_weighted_edges {n : Nat} (hn : 0<n) (d : Nat) (S : Fin n → Finset (Fin n))
    (C : Circuit) (deg : DegreeBound S d) (thin : Thin S)
    (mono : Monotone2 C) (comp : ComputesIncidence S C) :
    (edgesOf S).card ≤ C.size+2*crosses n C+(crosses n C+heavyCount (lines n) C)*d^2 := by
  generalize h : crosses n C = k
  induction k using Nat.strong_induction_on generalizing S C with
  | ind k ih =>
    by_cases zero : k=0
    · have z := sharp_zero S C hn thin mono comp (h.trans zero)
      omega
    · obtain ⟨T,D,e,dm,dc,ds,dd,bill,why⟩ := weighted_step S C mono comp (by change 0<crosses n C; omega)
      change crosses n D < crosses n C at dd
      change e+crosses n D+heavyCount (lines n) D ≤ crosses n C+heavyCount (lines n) C at bill
      have retain : (∀ l, T l ⊆ S l) ∧ (edgesOf S).card ≤ (edgesOf T).card+e*d^2 := by
        rcases why with rfl|⟨P,L,small,rfl⟩
        · exact ⟨fun _ => Finset.Subset.rfl,Nat.le_add_right _ _⟩
        · exact ⟨residual_sub S P L,(cost_of_pins S P L deg).trans (Nat.add_le_add_left
            (Nat.mul_le_mul_right _ small) _)⟩
      have sub := ih (crosses n D) (by omega) T D (sub_degree retain.1 deg)
        (sub_thin retain.1 thin) dm dc rfl
      rw [h] at bill
      have mult := Nat.mul_le_mul_right (d^2) bill
      simp only [Nat.add_mul] at mult sub ⊢
      omega

theorem sharp_weighted_price {n q : Nat} (hn : n=q^2+q+1) (hq : 199 ≤ q)
    (S : Fin n → Finset (Fin n)) (C : Circuit) (degree : ∀ l, (S l).card=q+1)
    (thin : Thin S) (mono : Monotone2 C) (comp : ComputesIncidence S C)
    (few : 3*(crosses n C+heavyCount (lines n) C) ≤ 2*q) : n*(q+1) ≤ 3*C.size+6*crosses n C := by
  have deg : DegreeBound S (q+1) := ⟨fun l => (degree l).le,
    MixedPricing.point_degree (by omega) hn S degree thin⟩
  have bound := sharp_weighted_edges (show 0<n by rw [hn]; omega) _ S C deg thin mono comp
  rw [edges_count S degree] at bound
  have cap := Nat.mul_le_mul_right ((q+1)^2) few
  rw [Nat.mul_assoc] at cap
  rw [Nat.mul_assoc] at cap
  have mass : n*(q+1)=q*(q+1)^2+(q+1) := by rw [hn]; ring
  omega

open GeometryTail
variable {n : Nat}
theorem sharp_tracked {d : Nat} (hn : 0 < n) (S : Fin n → Finset (Fin n)) (C : Circuit)
    (deg : DegreeBound S d) (thin : Thin S) (mono : Monotone2 C) (comp : ComputesIncidence S C)
    (R : Finset (Fin n)) (m : Nat) (degree : ∀ l ∈ R, m ≤ (S l).card) :
    (R.card - crosses n C*(d+1))*(m-crosses n C) ≤ C.size+2*crosses n C := by
  generalize h : crosses n C = k
  induction k using Nat.strong_induction_on generalizing S C R m with
  | ind k ih =>
    by_cases zero : k=0
    · have base := (edgeFloor S R m degree).trans (sharp_zero S C hn thin mono comp (h.trans zero))
      simpa [zero] using base
    obtain ⟨T,D,dm,dc,sz,less,reason⟩ := oneStep S C mono comp (by change 0 < crosses n C; omega)
    have next : ∃ U : Finset (Fin n), (∀ l, T l ⊆ S l) ∧ R.card ≤ U.card + (d+1) ∧
        ∀ l ∈ U, m-1 ≤ (T l).card := by
      rcases reason with rfl | ⟨P,L,pc,lc,_,rfl⟩
      · exact ⟨R,fun _ => Finset.Subset.rfl,by omega,fun l hl => (Nat.sub_le _ _).trans (degree l hl)⟩
      · refine ⟨R ∩ availableLines S P L,residual_sub S P L,lineLoss S R P L pc lc deg,?_⟩
        intro l hl
        obtain ⟨hr,al⟩ := Finset.mem_inter.mp hl
        have a := degreeLoss S P L l lc thin al
        have b := degree l hr
        omega
    obtain ⟨U,sub,uc,ud⟩ := next
    change crosses n D < crosses n C at less
    have result :=  ih (crosses n D) (by omega) T D (sub_degree sub deg) (sub_thin sub thin)
      dm dc U (m-1) ud rfl
    have kcap := Nat.mul_le_mul_right (d+1) (show crosses n D+1 ≤ k by omega)
    rw [Nat.add_mul,Nat.one_mul] at kcap
    exact (Nat.mul_le_mul (show R.card-k*(d+1) ≤ U.card-crosses n D*(d+1) by omega)
      (show m-k ≤ (m-1)-crosses n D by omega)).trans (result.trans (by omega))

theorem sharp_uniform {q : Nat} (S : Fin n → Finset (Fin n)) (C : Circuit) (hq : 0 < q)
    (hn : n=q^2+q+1) (degree : ∀ l, (S l).card = q+1) (thin : Thin S)
    (mono : Monotone2 C) (comp : ComputesIncidence S C) :
    (n-crosses n C*(q+2))*(q+1-crosses n C) ≤ C.size+2*crosses n C := by
  have deg : DegreeBound S (q+1) := ⟨fun l => (degree l).le,MixedPricing.point_degree hq hn S degree thin⟩
  have cap := sharp_tracked (by omega : 0<n) S C deg thin mono comp Finset.univ (q+1)
    (fun l _ => (degree l).ge)
  simpa [Nat.add_assoc] using cap

theorem one_third (q n c : Nat) (hn : n=q^2+q+1) (hc : 45*c≤19*q) :
    n*(q+1) ≤ 3*((n-c*(q+2))*(q+1-c)) := by
  have prod := Nat.mul_le_mul_right (q+2) hc
  have safe : c*(q+2) ≤ n := by nlinarith only [prod,hn]
  have safe' : c ≤ q+1 := by omega
  have h1 := Nat.sub_add_cancel safe
  have h2 := Nat.sub_add_cancel safe'
  have lft : 26*q^2+7*q+45 ≤ 45*(n-c*(q+2)) := by nlinarith only [prod,h1,hn]
  have rgt : 26*q+45 ≤ 45*(q+1-c) := by omega
  have mult := Nat.mul_le_mul lft rgt
  rw [hn] at mult ⊢
  nlinarith only [mult]

theorem sharp_uniform_price {q n : Nat} (S : Fin n → Finset (Fin n)) (C : Circuit)
    (hq : 199 ≤ q) (hn : n=q^2+q+1) (degree : ∀ l, (S l).card = q+1) (thin : Thin S)
    (mono : Monotone2 C) (comp : ComputesIncidence S C) (few : 45*crosses n C ≤ 19*q) :
    n*(q+1) ≤ 3*C.size+6*crosses n C := by
  have mass := one_third q n (crosses n C) hn few
  have cap := sharp_uniform S C (by omega) hn degree thin mono comp
  omega

theorem sharp_official : (∀ (x1 x2 : ℕ) (x3 : Fin x2 → Finset (Fin x2)) (x4 : PEqualNP.CircuitLowerBounds.Circuit),   (199 : ℕ) ≤ x1 →     x2 = x1 ^ (2 : ℕ) + x1 + (1 : ℕ) →       (∀ (x7 : Fin x2), (x3 x7).card = x1 + (1 : ℕ)) →         (∀ (x8 x9 : Fin x2), x8 ≠ x9 → (x3 x8 ∩ x3 x9).card ≤ (1 : ℕ)) →           PEqualNP.MetaComplexity.Monotone2 x4 →             PEqualNP.GenericRejection.ComputesIncidence x3 x4 →               have x11 : ℕ := PEqualNP.CrossAnd.crossCount (x2 + x2) (Finset.map (Fin.natAddEmb x2) Finset.univ) x4;               (45*x11 ≤ 19*x1 ∨ 3*(x11+heavyCount (lines x2) x4) ≤ 2*x1) → ∃ (x12 : ℕ) (x13 : ℕ) (x14 : ℕ) (x15 : Fin x12 → Finset (Fin x2)) (x16 : Fin x12 → Finset (Fin x2)), x12 ≤ x4.size + x11 ∧ x13 + x14 ≤ (2 : ℕ) * x4.size + (94 : ℕ) * x11 ∧ PEqualNP.SharedBlockCost.HasOrCost x2 (Finset.image x15 Finset.univ) x13 ∧ PEqualNP.SharedBlockCost.HasOrCost x2 (Finset.image x16 Finset.univ) x14 ∧ ∀ (x17 x18 : Fin x2), x18 ∈ x3 x17 → ∃ (x20 : Fin x12), x18 ∈ x15 x20 ∧ x17 ∈ x16 x20 ∧ ((((2 : ℕ) ≤ (x16 x20).card ∨ (x15 x20).card ≤ (1 : ℕ)) ∧ ∀ x21 ∈ x16 x20, x18 ∈ x3 x21) ∨ ((2 : ℕ) ≤ (x15 x20).card ∨ (x16 x20).card ≤ (1 : ℕ)) ∧ ∀ x21 ∈ x15 x20, x21 ∈ x3 x17)) := by
  intro q n S C hq hn degrees thin mono comp c few
  apply from_numeric q n S C hq hn degrees thin mono comp
  have bound : n*(q+1) ≤ 3*C.size+6*crosses n C := by
    rcases few with few|few
    · exact sharp_uniform_price S C hq hn degrees thin mono comp few
    · exact sharp_weighted_price hn hq S C degrees thin mono comp few
  change n*(q+1) ≤ 3*C.size + 95*crosses n C
  omega

end PlaneStars8433.Sharp

namespace PlaneStars8433.Sharp
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.GenericRejection PEqualNP.SyntacticMultilinear PEqualNP.CrossAnd PEqualNP.Outside.L_meta_4592
open scoped Classical
theorem reserved_labels : ∀ (x1 : ℕ) (x2 : Fin x1 → Finset (Fin x1)) (x3 : PEqualNP.CircuitLowerBounds.Circuit), (0 : ℕ) < x1 → PEqualNP.MetaComplexity.Monotone2 x3 → PEqualNP.GenericRejection.ComputesIncidence x2 x3 → PEqualNP.CrossAnd.crossCount (x1 + x1) (Finset.map (Fin.natAddEmb x1) Finset.univ) x3 = (0 : ℕ) → ∃ (x8 : Fin x3.size → Fin x1) (x9 : Fin x3.size → Fin x1) (x10 : Fin x3.size → Fin (3 : ℕ)), (∀ j, blending x1 x3 j → x10 j = 1 ∧ x8 j = x9 j) ∧ ∀ (x11 x12 : Fin x1), x11 ∈ x2 x12 → ∃ (x14 : Fin x3.size), x10 x14 = (0 : Fin (3 : ℕ)) ∧ x11 = x8 x14 ∧ x12 = x9 x14 ∨ x10 x14 = (1 : Fin (3 : ℕ)) ∧ x8 x14 ≠ x9 x14 ∧ x11 = x9 x14 ∧ x8 x14 ∈ x2 x12 ∧ x9 x14 ∈ x2 x12 ∨ x10 x14 = (2 : Fin (3 : ℕ)) ∧ x8 x14 ≠ x9 x14 ∧ x12 = x9 x14 ∧ x11 ∈ x2 (x8 x14) ∧ x11 ∈ x2 (x9 x14) := by
  intro n S C hx1 hmono hcomp hcross
  have hno : ∀ j < C.gates.length, ¬ PEqualNP.CrossAnd.IsCrossAnd (n + n) (Finset.map (Fin.natAddEmb n) Finset.univ) C j := by
    intro j hj hc
    have hmem : j ∈ (Finset.range C.gates.length).filter (fun j => PEqualNP.CrossAnd.IsCrossAnd (n + n) (Finset.map (Fin.natAddEmb n) Finset.univ) C j) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hc⟩
    have hpos : 0 < PEqualNP.CrossAnd.crossCount (n + n) (Finset.map (Fin.natAddEmb n) Finset.univ) C :=
      Finset.card_pos.2 ⟨j, hmem⟩
    omega
  let d0 : Fin n := ⟨0, hx1⟩
  refine ⟨fun j => (labels n d0 C j).1,
    fun j => (labels n d0 C j).2.1,
    fun j => (labels n d0 C j).2.2, ?_, ?_⟩
  · intro j hj; simp [labels_of_blending d0 C j hj]
  intro p l hpl
  have hev : PEqualNP.Outside.L_meta_4592.wval n C C.output {p} {l} = true := by
    change C.eval (PEqualNP.GenericRejection.incidenceInput {p} {l}) = true
    rw [hcomp {p} {l}]
    exact decide_eq_true ⟨p, Finset.mem_singleton_self p, l, Finset.mem_singleton_self l, hpl⟩
  have hout : C.output < n + n + C.gates.length := by
    by_contra hno_out
    have hf := PEqualNP.Outside.L_meta_4592.wval_ge_end C C.output (Nat.le_of_not_lt hno_out) {p} {l}
    rw [hev] at hf
    cases hf
  have hbelow : ∀ X Y : Finset (Fin n),
      PEqualNP.Outside.L_meta_4592.wval n C C.output X Y = true →
      PEqualNP.GenericRejection.incidenceFun S X Y = true := by
    intro X Y hXY
    have hce : C.eval (PEqualNP.GenericRejection.incidenceInput X Y) = true := hXY
    rw [hcomp X Y] at hce
    exact hce
  exact oriented_below S hmono hno C.output hout hbelow p l hev

theorem reserved_zero {N : Nat} (S : Fin N → Finset (Fin N)) (C : Circuit)
    (hn : 0 < N)
    (thin : ∀ l m : Fin N, l≠m → (S l ∩ S m).card ≤ 1)
    (mono : Monotone2 C) (comp : ComputesIncidence S C)
    (zero : crossCount (N+N) (Finset.univ.map (Fin.natAddEmb N)) C = 0) :
    (edgesOf S).card+(Finset.univ.filter (blending N C)).card ≤ C.size := by
  classical
  -- Two named points determine at most one line, and two named lines meet in at most one point.
  let lineOf (a b : Fin N) :=
    if e : ∃ l, a ∈ S l ∧ b ∈ S l then e.choose else a
  let pointOf (a b : Fin N) :=
    if e : ∃ p, p ∈ S a ∧ p ∈ S b then e.choose else a
  have joinHit {a b l : Fin N} (ab : a≠b) (ha : a ∈ S l) (hb : b ∈ S l) : lineOf a b = l := by
    have e : ∃ l, a ∈ S l ∧ b ∈ S l := ⟨l,ha,hb⟩
    rw [show lineOf a b = e.choose from dite_eq_left e]
    by_contra ne
    exact ab (Finset.card_le_one.mp (thin e.choose l ne)
      a (Finset.mem_inter.mpr ⟨e.choose_spec.1,ha⟩)
      b (Finset.mem_inter.mpr ⟨e.choose_spec.2,hb⟩))
  have meetHit {a b p : Fin N} (ab : a≠b) (ha : p ∈ S a) (hb : p ∈ S b) : pointOf a b = p := by
    have e : ∃ p, p ∈ S a ∧ p ∈ S b := ⟨p,ha,hb⟩
    rw [show pointOf a b = e.choose from dite_eq_left e]
    exact Finset.card_le_one.mp (thin a b ab) _ (Finset.mem_inter.mpr e.choose_spec)
      _ (Finset.mem_inter.mpr ⟨ha,hb⟩)

  obtain ⟨a,b,t,dead,cover⟩ := reserved_labels N S C hn mono comp zero
  let charge (g : Fin C.size) : Fin N × Fin N :=
    if t g=0 then (a g,b g) else if t g=1 then (b g,lineOf (a g) (b g))
    else (pointOf (a g) (b g),b g)
  let avail : Finset (Fin C.size) := Finset.univ.filter fun g => ¬blending N C g
  have covered : edgesOf S ⊆ avail.image charge := by
    rintro ⟨p,l⟩ he
    obtain ⟨g,h|h|h⟩ := cover p l ((edge_mem S p l).mp he)
    · obtain ⟨code,rfl,rfl⟩ := h
      have valid : g ∈ avail := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hg => by
        have e := (dead g hg).1; omega⟩
      exact Finset.mem_image.mpr ⟨g,valid,by simp [charge,code]⟩
    · obtain ⟨code,ne,rfl,ha,hb⟩ := h
      have valid : g ∈ avail := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hg => ne (dead g hg).2⟩
      exact Finset.mem_image.mpr ⟨g,valid,by simp [charge,code,joinHit ne ha hb]⟩
    · obtain ⟨code,ne,rfl,ha,hb⟩ := h
      have valid : g ∈ avail := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hg => ne (dead g hg).2⟩
      exact Finset.mem_image.mpr ⟨g,valid,by simp [charge,code,meetHit ne ha hb]⟩
  have edgeCap : (edgesOf S).card ≤ avail.card := (Finset.card_le_card covered).trans Finset.card_image_le
  have both := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin C.size))) (blending N C)
  change _ + avail.card = _ at both
  simp only [Finset.card_univ,Fintype.card_fin] at both
  omega

end PlaneStars8433.Sharp

namespace PlaneStars8433.Matching
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.GenericRejection PEqualNP.SyntacticMultilinear PEqualNP.CrossAnd PEqualNP.Outside.L_meta_4592
open PlaneStars8433.Sharp
variable {n k : Nat}

private abbrev M (n : Nat) := Finset.map (Fin.natAddEmb n) (Finset.univ : Finset (Fin n))

private def Sound (S : Fin n → Finset (Fin n)) (C : Circuit) (w : Nat) :=
  ∀ X Y, wval n C w X Y = true → incidenceFun S X Y = true

private def seen (p l : Fin k → Fin n) (C : Circuit) (w : Nat) : Finset (Fin k) :=
  Finset.univ.filter fun i => wval n C w {p i} {l i} = true

private def active (p l : Fin k → Fin n) (C : Circuit) (w u : Nat) : Finset (Fin k) :=
  if u<w then seen p l C u else ∅

private noncomputable def label (p l : Fin k → Fin n) (C : Circuit) (fallback : Fin k) (j : Fin C.size) : Fin k :=
  let w := n+n+j.val
  let a := C.gates[j.val].inputs.getD 0 0
  let b := C.gates[j.val].inputs.getD 1 0
  max (pick (active p l C w a) fallback) (pick (active p l C w b) fallback)

private theorem only_points {C : Circuit} {w : Nat} (hw : w<n+n+C.gates.length)
    (pure : Disjoint (support (n+n) C w) (M n)) (X Y Z : Finset (Fin n)) :
    wval n C w X Y = wval n C w X Z := by
  apply wval_eq_of_support w hw
  intro z hz
  exact ⟨fun _ _ => Iff.rfl,fun l eq =>
    False.elim (Finset.disjoint_left.mp pure hz (eq ▸ fin_natAdd_mem_M l))⟩

private theorem only_lines {C : Circuit} {w : Nat} (hw : w<n+n+C.gates.length)
    (pure : support (n+n) C w ⊆ M n) (X Y Z : Finset (Fin n)) :
    wval n C w X Y = wval n C w Z Y := by
  apply wval_eq_of_support w hw
  intro z hz
  exact ⟨fun p eq => False.elim (fin_castAdd_not_mem_M p (eq ▸ pure hz)),fun _ _ => Iff.rfl⟩

private theorem match_cover {S : Fin n → Finset (Fin n)} (C : Circuit) (p l : Fin k → Fin n)
    (d : Fin k) (mono : Monotone2 C)
    (noCross : ∀ j < C.size, ¬IsCrossAnd (n+n) (M n) C j)
    (conflict : ∀ i j, i ≠ j → p i ∉ S (l j) ∨ p j ∉ S (l i)) :
    ∀ w < n+n+C.size, Sound S C w → ∀ i ∈ seen p l C w, i ≠ pick (seen p l C w) d →
      ∃ j : Fin C.size, blending n C j ∧ i = label p l C d j := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro bound sound i member diff
    have fire : wval n C w {p i} {l i} = true := (Finset.mem_filter.mp member).2
    have pointNeeded : ¬support (n+n) C w ⊆ M n := by
      intro pure
      have eq := only_lines bound pure {p i} {l i} ∅
      have bad := sound ∅ {l i} (eq ▸ fire)
      simp [incidenceFun] at bad
    have lineNeeded : ¬Disjoint (support (n+n) C w) (M n) := by
      intro pure
      have eq := only_points bound pure {p i} {l i} ∅
      have bad := sound {p i} ∅ (eq ▸ fire)
      simp [incidenceFun] at bad
    have gate : n+n≤w := by
      by_contra! input
      rw [support_input (n+n) C w input] at lineNeeded pointNeeded
      by_cases side : (⟨w,input⟩ : Fin (n+n)) ∈ M n
      · exact pointNeeded (Finset.singleton_subset_iff.mpr side)
      · exact lineNeeded (Finset.disjoint_singleton_left.mpr side)
    let j := w-(n+n)
    have hj : j<C.gates.length := by change w-(n+n)<C.size; omega
    have atGate : w=n+n+j := by dsimp [j]; omega
    have descend (u : Nat) (lt : u<w) (same : ∀ X Y, wval n C w X Y = wval n C u X Y) :
        ∃ g : Fin C.size, blending n C g ∧ i = label p l C d g := by
      have eq : seen p l C w = seen p l C u := by ext x; simp [seen,same]
      exact ih u lt (by omega) (fun X Y h => sound X Y ((same X Y).symm ▸ h)) i (eq ▸ member) (eq ▸ diff)
    obtain ⟨ops,arity⟩ := mono C.gates[j] (List.getElem_mem hj)
    rcases ins : C.gates[j].inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c,tail⟩⟩⟩
    · rcases ops with op|op
      · have bad := sound ∅ ∅ (by rw [atGate,wval_gate C j hj,ins,op]; rfl)
        simp [incidenceFun] at bad
      · rw [atGate,wval_gate C j hj,ins,op] at fire
        cases fire
    · by_cases lt : a<w
      · apply descend a lt
        intro X Y
        rcases ops with op|op <;> rw [atGate,wval_gate C j hj,ins,op] <;> simp [GateOp.eval,(atGate ▸ lt)]
      · rcases ops with op|op <;> rw [atGate,wval_gate C j hj,ins,op] at fire <;>
          simp [GateOp.eval,(show ¬a<n+n+j by omega)] at fire
    · rcases ops with op|op
      · have hval (X Y : Finset (Fin n)) : wval n C w X Y =
            ((if a<w then wval n C a X Y else false) && (if b<w then wval n C b X Y else false)) := by
          rw [atGate,wval_gate C j hj,op,ins]; simp [GateOp.eval]
        have pos := fire
        rw [hval,Bool.and_eq_true] at pos
        have ha : a<w := by by_contra h; simp [h] at pos
        have hb : b<w := by by_contra h; simp [h] at pos
        simp only [ite_eq_left ha,ite_eq_left hb] at pos
        have both (X Y : Finset (Fin n)) : wval n C w X Y = (wval n C a X Y && wval n C b X Y) := by
          simpa [ha,hb] using hval X Y
        have pure := crossAnd_split hj (noCross j hj) op a b ins
        simp only [operandSupport,ite_eq_left (show a<n+n+j by omega),ite_eq_left (show b<n+n+j by omega)] at pure
        have indProduct (a' b' : Nat) (va : a'<w) (vb : b'<w)
            (points : Disjoint (support (n+n) C a') (M n)) (lines : support (n+n) C b' ⊆ M n)
            (prod : ∀ X Y, wval n C w X Y = (wval n C a' X Y && wval n C b' X Y)) : False := by
          have cross (x y : Fin k) (fx : x ∈ seen p l C w) (fy : y ∈ seen p l C w) : p x ∈ S (l y) := by
            have xgood := (Finset.mem_filter.mp fx).2
            have ygood := (Finset.mem_filter.mp fy).2
            change wval n C w {p x} {l x} = true at xgood
            change wval n C w {p y} {l y} = true at ygood
            rw [prod,Bool.and_eq_true] at xgood ygood
            have xx := (only_points (by omega) points {p x} {l x} {l y}).symm.trans xgood.1
            have yy := (only_lines (by omega) lines {p y} {l y} {p x}).symm.trans ygood.2
            have ok := sound {p x} {l y} (by rw [prod,xx,yy]; rfl)
            simpa [incidenceFun] using ok
          have pickIn := pick_mem ⟨_,member⟩ d
          rcases conflict i _ diff with hx|hy
          · exact hx (cross _ _ member pickIn)
          · exact hy (cross _ _ pickIn member)
        rcases pure with (empty|empty)|⟨ap,bl⟩|⟨bp,al⟩
        · apply descend b hb
          intro X Y
          have eq := (wval_const_of_empty_support (by omega) empty X Y).trans
            (wval_const_of_empty_support (by omega) empty {p i} {l i}).symm
          simp [both,eq.trans pos.1]
        · apply descend a ha
          intro X Y
          have eq := (wval_const_of_empty_support (by omega) empty X Y).trans
            (wval_const_of_empty_support (by omega) empty {p i} {l i}).symm
          simp [both,eq.trans pos.2]
        · exact (indProduct a b ha hb ap bl both).elim
        · exact (indProduct b a hb ha bp al (fun X Y => (both X Y).trans (Bool.and_comm _ _))).elim
      · have hval (X Y : Finset (Fin n)) : wval n C w X Y =
            ((if a<w then wval n C a X Y else false) || (if b<w then wval n C b X Y else false)) := by
          rw [atGate,wval_gate C j hj,op,ins]; simp [GateOp.eval]
        have union : seen p l C w = active p l C w a ∪ active p l C w b := by
          ext x
          by_cases ha : a<w <;> by_cases hb : b<w <;> simp [seen,active,ha,hb,hval]
        rcases merge_cases _ _ d i (union ▸ member) (union ▸ diff) with ⟨am,ad⟩|⟨bm,bd⟩|here
        · have ha : a<w := by by_contra h; simp [active,h] at am
          have asound : Sound S C a := by
            intro X Y yes
            exact sound X Y (by rw [hval]; simp [ha,yes])
          exact ih a ha (by omega) asound i (by simpa [active,ha] using am) (by simpa [active,ha] using ad)
        · have hb : b<w := by by_contra h; simp [active,h] at bm
          have bsound : Sound S C b := by
            intro X Y yes
            exact sound X Y (by rw [hval]; simp [hb,yes])
          exact ih b hb (by omega) bsound i (by simpa [active,hb] using bm) (by simpa [active,hb] using bd)
        · refine ⟨⟨j,hj⟩,⟨op,by simp [ins],atGate ▸ lineNeeded,atGate ▸ pointNeeded⟩,?_⟩
          simpa [label,ins,←atGate] using here
    · rw [ins] at arity
      simp at arity

noncomputable instance (n : Nat) (C : Circuit) : DecidablePred (blending n C) :=
  Classical.decPred _

theorem fooling_bound (S : Fin n → Finset (Fin n)) (C : Circuit) (p l : Fin k → Fin n)
    (inc : ∀ i, p i ∈ S (l i)) (conflict : ∀ i j, i ≠ j → p i ∉ S (l j) ∨ p j ∉ S (l i))
    (mono : Monotone2 C) (comp : ComputesIncidence S C) (zero : crossCount (n+n) (M n) C = 0) :
    k ≤ 1+(Finset.univ.filter (blending n C)).card := by
  classical
  by_cases none : k=0
  · omega
  let d : Fin k := ⟨0,by omega⟩
  have noCross (j : Nat) (hj : j<C.size) : ¬IsCrossAnd (n+n) (M n) C j := by
    intro cross
    have positive : 0<crossCount (n+n) (M n) C := Finset.card_pos.mpr
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,cross⟩⟩
    omega
  have sound : Sound S C C.output := fun X Y h => comp X Y ▸ h
  have all : seen p l C C.output = Finset.univ := by
    ext i
    have yes : wval n C C.output {p i} {l i} = true := by
      change C.eval _ = true
      rw [comp]; simpa [incidenceFun] using inc i
    simp [seen,yes]
  have live := (Finset.mem_filter.mp (show d ∈ seen p l C C.output from all ▸ Finset.mem_univ _)).2
  have good : C.output<n+n+C.size := by
    by_contra! bad
    have no := wval_ge_end C C.output bad {p d} {l d}
    change wval n C C.output {p d} {l d} = true at live
    rw [no] at live
    contradiction
  let start := pick (seen p l C C.output) d
  let gs := Finset.univ.filter (blending n C)
  have subset : Finset.univ ⊆ insert start (gs.image (label p l C d)) := by
    intro i _
    by_cases same : i=start
    · exact Finset.mem_insert.mpr (Or.inl same)
    · obtain ⟨j,blend,eq⟩ := match_cover C p l d mono noCross conflict C.output good sound
        i (all ▸ Finset.mem_univ i) same
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,blend⟩,eq.symm⟩))
  have ct := (Finset.card_le_card subset).trans (Finset.card_insert_le _ _)
  have bound := Finset.card_image_le (s:=gs) (f:=label p l C d)
  simpa [gs,Nat.add_comm] using ct.trans (Nat.add_le_add_right bound 1)

theorem matching_bound (S : Fin n → Finset (Fin n)) (C : Circuit) (p l : Fin k → Fin n)
    (pi : Function.Injective p) (li : Function.Injective l) (inc : ∀ i, p i ∈ S (l i))
    (thin : ∀ x y, x ≠ y → (S x ∩ S y).card ≤ 1) (mono : Monotone2 C)
    (comp : ComputesIncidence S C) (zero : crossCount (n+n) (M n) C = 0) :
    k ≤ 1+(Finset.univ.filter (blending n C)).card := by
  apply fooling_bound S C p l inc _ mono comp zero
  intro i j ne
  by_contra! h
  exact ne (pi (Finset.card_le_one.mp (thin _ _ (fun eq => ne (li eq))) _ (Finset.mem_inter.mpr ⟨inc i,h.1⟩)
    _ (Finset.mem_inter.mpr ⟨h.2,inc j⟩)))


theorem finset_matching_bound (S : Fin n → Finset (Fin n)) (C : Circuit) (F : Finset (Fin n × Fin n))
    (pi : Set.InjOn Prod.fst (F : Set (Fin n × Fin n)))
    (li : Set.InjOn Prod.snd (F : Set (Fin n × Fin n)))
    (inc : ∀ e ∈ F, e.1 ∈ S e.2) (thin : ∀ x y, x ≠ y → (S x ∩ S y).card ≤ 1)
    (mono : Monotone2 C) (comp : ComputesIncidence S C) (zero : crossCount (n+n) (M n) C = 0) :
    F.card ≤ 1+(Finset.univ.filter (blending n C)).card := by
  let e : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  apply matching_bound S C (fun i => (e i).val.1) (fun i => (e i).val.2) _ _ _ thin mono comp zero
  · intro i j h
    exact e.injective (Subtype.ext (pi (e i).2 (e j).2 h))
  · intro i j h
    exact e.injective (Subtype.ext (li (e i).2 (e j).2 h))
  · intro i
    exact inc _ (e i).2

end PlaneStars8433.Matching

#print axioms PlaneStars8433.Matching.fooling_bound
#print axioms PlaneStars8433.Matching.finset_matching_bound

namespace PlaneStars8433.Sharp
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection
open scoped Classical

theorem matching_price {n k : Nat} (S : Fin n → Finset (Fin n)) (C : Circuit) (p l : Fin k → Fin n)
    (hn : 0 < n) (pi : Function.Injective p) (li : Function.Injective l) (inc : ∀ i, p i ∈ S (l i))
    (thin : Thin S) (mono : Monotone2 C) (comp : ComputesIncidence S C) (zero : crosses n C = 0) :
    (edgesOf S).card+k ≤ C.size+1 := by
  have a := reserved_zero S C hn thin mono comp zero
  have b := Matching.matching_bound S C p l pi li inc thin mono comp zero
  omega

theorem line_representatives {n d : Nat} (S : Fin n → Finset (Fin n)) (pos : 0<d)
    (ld : ∀ l, d ≤ (S l).card) (pd : ∀ p, (Finset.univ.filter fun l => p ∈ S l).card ≤ d) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ l, f l ∈ S l := by
  classical
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' S).mp
  intro K
  let rel (l p : Fin n) := p ∈ S l
  let U := K.biUnion S
  apply Nat.le_of_mul_le_mul_right _ pos
  apply Finset.card_mul_le_card_mul (s:=K) (t:=U) rel
  · intro l hl
    have eq : U.bipartiteAbove rel l = S l := by
      ext p
      simp only [Finset.mem_bipartiteAbove,rel,U,Finset.mem_biUnion]
      exact ⟨fun h => h.2,fun hp => ⟨⟨l,hl,hp⟩,hp⟩⟩
    rw [eq]; exact ld l
  · intro p _
    apply le_trans _ (pd p)
    apply Finset.card_le_card
    exact fun l h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_bipartiteBelow rel).mp h |>.2⟩

theorem plane_zero_lower {n q : Nat} (S : Fin n → Finset (Fin n)) (C : Circuit) (hq : 0<q)
    (order : n=q^2+q+1) (degree : ∀ l, (S l).card=q+1) (thin : Thin S)
    (mono : Monotone2 C) (comp : ComputesIncidence S C) (zero : crosses n C=0) :
    n*(q+1)+n-1 ≤ C.size := by
  obtain ⟨f,inj,inc⟩ := line_representatives S (Nat.succ_pos q) (fun l => (degree l).ge)
    (MixedPricing.point_degree hq order S degree thin)
  have bound := matching_price S C f id (by omega) inj Function.injective_id inc thin mono comp zero
  rw [edges_count S degree] at bound
  omega

end PlaneStars8433.Sharp

#print axioms PlaneStars8433.Sharp.sharp_official
#print axioms PlaneStars8433.Sharp.matching_price
#print axioms PlaneStars8433.Sharp.plane_zero_lower

namespace PlaneStars8433.StarConstruction
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
  PEqualNP.GenericRejection PEqualNP.SyntacticMultilinear PEqualNP.CrossAnd PEqualNP.Outside.L_meta_4592
variable {n : Nat}

private abbrev M (n : Nat) := Finset.map (Fin.natAddEmb n) (Finset.univ : Finset (Fin n))

private def Good (n : Nat) (C : Circuit) :=
  Monotone2 C ∧ ∀ j < C.size, ¬IsCrossAnd (n+n) (M n) C j

private def Wire (n : Nat) (C : Circuit) (u : Nat) (F : Finset (Fin n) → Finset (Fin n) → Prop) :=
  u<n+n+C.size ∧ ∀ X Y, wval n C u X Y = true ↔ F X Y

private def Ext (C D : Circuit) := ∃ t : List Gate, D.gates=C.gates++t

private lemma ext_refl (C : Circuit) : Ext C C := ⟨[],by simp⟩

private lemma ext_trans {A B C : Circuit} (ab : Ext A B) (bc : Ext B C) : Ext A C := by
  obtain ⟨u,hu⟩ := ab
  obtain ⟨v,hv⟩ := bc
  exact ⟨u++v,by simp [hv,hu]⟩

private lemma inherited {C D : Circuit} (extn : Ext C D) {u : Nat}
    {F : Finset (Fin n) → Finset (Fin n) → Prop} (hu : Wire n C u F) : Wire n D u F := by
  obtain ⟨tail,append⟩ := extn
  have bound := hu.1
  refine ⟨by simp [Circuit.size,append] at bound ⊢; omega,?_⟩
  intro X Y
  change (run D.gates (incidenceInput X Y)).getD u false = true ↔ _
  rw [append,run_append,run_getD _ _ _ (by rw [run_length,incidenceInput_length]; exact bound)]
  exact hu.2 X Y

private def add (n : Nat) (C : Circuit) (op : GateOp) (u v : Nat) : Circuit :=
  ⟨C.gates++[⟨op,[u,v]⟩],n+n+C.size⟩

private theorem size_add (C : Circuit) (op : GateOp) (u v : Nat) :
    (add n C op u v).size = C.size+1 := by simp [add,Circuit.size]

private theorem prefix_add (C : Circuit) (op : GateOp) (u v : Nat) : Ext C (add n C op u v) :=
  ⟨_,rfl⟩

private theorem keep_support (C : Circuit) (op : GateOp) (u v i : Nat) (bound : i<n+n+C.size) :
    support (n+n) (add n C op u v) i = support (n+n) C i := by
  simp only [support,supports,add,List.foldl_append,List.foldl_cons,List.foldl_nil,supportStep]
  apply List.getD_append
  exact (supports_length (n+n) C).symm ▸ bound

private theorem keep_operand (C : Circuit) (op : GateOp) (u v j i : Nat) (old : j<C.size) :
    operandSupport (n+n) (add n C op u v) j i = operandSupport (n+n) C j i := by
  unfold operandSupport
  split
  · exact keep_support C op u v i (by omega)
  · rfl

private theorem add_good {C : Circuit} (ok : Good n C) (op : GateOp) (u v : Nat)
    (shape : op=.or ∨ (op=.and ∧ Disjoint (support (n+n) C u) (M n) ∧ support (n+n) C v ⊆ M n))
    (hu : u<n+n+C.size) (hv : v<n+n+C.size) : Good n (add n C op u v) := by
  constructor
  · intro g h
    obtain old|newGate := List.mem_append.mp h
    · exact ok.1 g old
    · obtain rfl := List.mem_singleton.mp newGate
      rcases shape with rfl|⟨rfl,_,_⟩ <;> simp
  · intro j hj
    by_cases earlier : j<C.size
    · intro hc
      apply ok.2 j earlier
      have same : gateAt (add n C op u v) j = gateAt C j := by
        simp [gateAt,add,List.getD_eq_getElem?_getD,List.getElem?_append_left earlier]
      simpa only [IsCrossAnd,same,keep_operand C op u v j _ earlier] using hc
    · rw [size_add] at hj
      have atEnd : j=C.gates.length := by change j=C.size; omega
      subst j
      have same : gateAt (add n C op u v) C.gates.length = ⟨op,[u,v]⟩ := by
        simp [gateAt,add,List.getD_eq_getElem?_getD]
      intro hc
      obtain ⟨isAnd,_,which⟩ := hc
      rw [same] at isAnd which
      rcases shape with rfl|⟨rfl,disj,sub⟩
      · cases isAnd
      · change u<n+n+C.gates.length at hu
        change v<n+n+C.gates.length at hv
        simp only [List.getD_cons_zero,List.getD_cons_succ,operandSupport,ite_eq_left hu,
          ite_eq_left hv,keep_support C _ _ _ u hu,keep_support C _ _ _ v hv] at which
        rcases which with ⟨inside,_⟩|⟨_,outside⟩
        · obtain ⟨z,hz⟩ := inside
          exact Finset.disjoint_left.mp disj (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
        · obtain ⟨z,hz⟩ := outside
          exact (Finset.mem_sdiff.mp hz).2 (sub (Finset.mem_sdiff.mp hz).1)

private theorem add_eval (C : Circuit) (op : GateOp) (u v : Nat)
    (X Y : Finset (Fin n)) :
    wval n (add n C op u v) (n+n+C.size) X Y = op.eval [wval n C u X Y,wval n C v X Y] := by
  change (run (C.gates++[_]) (incidenceInput X Y)).getD (n+n+C.size) false = _
  have len : (run C.gates (incidenceInput X Y)).length = n+n+C.size := by rw [run_length,incidenceInput_length]; rfl
  rw [run_append,←len]
  exact step_getD_last _ _

private theorem point (C : Circuit) (p : Fin n) :
    Wire n C p.val (fun X _ => p ∈ X) ∧ Disjoint (support (n+n) C p.val) (M n) := by
  have valid := p.isLt
  refine ⟨⟨by omega,fun X Y => ?_⟩,?_⟩
  · rw [wval_lt_in C _ (by omega),incidenceInput_getD_left _ _ _ valid]
    simp
  · rw [support_input (n+n) C p.val (by omega)]
    exact Finset.disjoint_singleton_left.mpr (fin_castAdd_not_mem_M p)

private theorem line (C : Circuit) (l : Fin n) :
    Wire n C (n+l.val) (fun _ Y => l ∈ Y) ∧ support (n+n) C (n+l.val) ⊆ M n := by
  have valid := l.isLt
  refine ⟨⟨by omega,fun X Y => ?_⟩,?_⟩
  · rw [wval_lt_in C _ (by omega),incidenceInput_getD_right _ _ _ (by omega) (by omega)]
    simp
  · rw [support_input (n+n) C _ (by omega)]
    apply Finset.singleton_subset_iff.mpr
    exact fin_natAdd_mem_M l

private theorem or_pure {C : Circuit} {u v : Nat} (hu : u<n+n+C.size) (hv : v<n+n+C.size)
    (pu : Disjoint (support (n+n) C u) (M n)) (pv : Disjoint (support (n+n) C v) (M n)) :
    Disjoint (support (n+n) (add n C .or u v) (n+n+C.size)) (M n) := by
  apply Finset.disjoint_left.mpr
  intro x hx hm
  obtain ⟨i,hi,hs⟩ := (mem_support_gate (C:=add n C .or u v) (j:=C.size) (by rw [←Circuit.size,size_add]; omega) x).mp hx
  have idx : C.size < (add n C .or u v).gates.length := by rw [←Circuit.size,size_add]; omega
  have ins : (add n C .or u v).gates[C.size].inputs=[u,v] := by simp [add,Circuit.size]
  rw [ins] at hi
  rcases (by simpa using hi : i=u ∨ i=v) with rfl|rfl
  · exact Finset.disjoint_left.mp pu (by simpa [operandSupport,hu,keep_support C .or i v i hu] using hs) hm
  · exact Finset.disjoint_left.mp pv (by simpa [operandSupport,hv,keep_support C .or u i i hv] using hs) hm

private theorem point_or (C : Circuit) (ok : Good n C) (A : Finset (Fin n)) (nz : A.Nonempty) :
    ∃ (D : Circuit) (u : Nat), Good n D ∧ Ext C D ∧ D.size=C.size+(A.card-1) ∧
      Wire n D u (fun X _ => ∃ p ∈ A, p ∈ X) ∧ Disjoint (support (n+n) D u) (M n) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty nz).elim
  | @insert p A fresh ih =>
    obtain rfl|nonempty := A.eq_empty_or_nonempty
    · obtain ⟨v,pure⟩ := point C p
      exact ⟨C,p.val,ok,ext_refl C,by simp,⟨v.1,fun X Y => by simpa using v.2 X Y⟩,pure⟩
    obtain ⟨D,u,good,extn,cost,wired,pure⟩ := ih nonempty
    obtain ⟨v,vpure⟩ := point D p
    have positive := Finset.card_pos.mpr nonempty
    refine ⟨add n D .or u p.val,n+n+D.size,add_good good _ _ _ (Or.inl rfl) wired.1 v.1,
      ext_trans extn (prefix_add ..),?_,⟨by rw [size_add]; omega,?_⟩,or_pure wired.1 v.1 pure vpure⟩
    · rw [size_add,cost,Finset.card_insert_of_notMem fresh]; omega
    · intro X Y
      rw [add_eval]
      simp only [GateOp.eval,List.any_cons,List.any_nil,Bool.or_false,id_eq,
        Bool.or_eq_true,wired.2 X Y,v.2 X Y,Finset.mem_insert]
      grind only

private theorem one_star (C : Circuit) (ok : Good n C) (A : Finset (Fin n)) (nz : A.Nonempty) (l : Fin n) :
    ∃ (D : Circuit) (u : Nat), Good n D ∧ Ext C D ∧ D.size=C.size+A.card ∧
      Wire n D u (fun X Y => l ∈ Y ∧ ∃ p ∈ A, p ∈ X) := by
  obtain ⟨D,u,good,extn,cost,wire,pure⟩ := point_or C ok A nz
  obtain ⟨v,sub⟩ := line D l
  have positive := Finset.card_pos.mpr nz
  refine ⟨add n D .and u (n+l.val),n+n+D.size,
    add_good good _ _ _ (Or.inr ⟨rfl,pure,sub⟩) wire.1 v.1,ext_trans extn (prefix_add ..),
    by rw [size_add,cost]; omega,⟨by rw [size_add]; omega,?_⟩⟩
  intro X Y
  rw [add_eval]
  simp [GateOp.eval,wire.2 X Y,v.2 X Y,and_comm]

private theorem stars (S : Fin n → Finset (Fin n)) (R : Finset (Fin n)) (ne : R.Nonempty)
    (pos : ∀ l ∈ R, (S l).Nonempty) :
    ∃ (C : Circuit) (u : Nat), Good n C ∧ C.size = (∑ l ∈ R, (S l).card)+(R.card-1) ∧
      Wire n C u (fun X Y => ∃ l ∈ R, l ∈ Y ∧ ∃ p ∈ S l, p ∈ X) := by
  classical
  induction R using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty ne).elim
  | @insert l R fresh ih =>
    have activeLine := pos l (Finset.mem_insert_self _ _)
    obtain rfl|nonempty := R.eq_empty_or_nonempty
    · let empty : Circuit := ⟨[],0⟩
      have good : Good n empty := by constructor <;> simp [empty,Monotone2,Circuit.size]
      obtain ⟨D,u,ok,_,cost,wire⟩ := one_star empty good (S l) activeLine l
      exact ⟨D,u,ok,by simpa [empty,Circuit.size] using cost,⟨wire.1,fun X Y => by simpa using wire.2 X Y⟩⟩
    obtain ⟨C,v,good,cost,wire⟩ := ih nonempty (fun l h => pos l (Finset.mem_insert_of_mem h))
    obtain ⟨D,u,ok,extn,sz,wired⟩ := one_star C good (S l) activeLine l
    have keep := inherited extn wire
    have positive := Finset.card_pos.mpr nonempty
    refine ⟨add n D .or u v,n+n+D.size,add_good ok _ _ _ (Or.inl rfl) wired.1 keep.1,
      ?_,⟨by rw [size_add]; omega,?_⟩⟩
    · rw [size_add,sz,cost,Finset.sum_insert fresh,Finset.card_insert_of_notMem fresh]; omega
    · intro X Y
      rw [add_eval]
      simp [GateOp.eval,wired.2 X Y,keep.2 X Y]

theorem uniform_upper {q : Nat} (hn : 0<n) (S : Fin n → Finset (Fin n)) (deg : ∀ l, (S l).card=q+1) :
    ∃ C : Circuit, Monotone2 C ∧ ComputesIncidence S C ∧ crossCount (n+n) (M n) C=0 ∧
      C.size=n*(q+1)+n-1 := by
  classical
  obtain ⟨D,u,ok,cost,wire⟩ := stars S Finset.univ ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    (fun l _ => Finset.card_pos.mp (by rw [deg]; omega))
  let C : Circuit := {D with output:=u}
  refine ⟨C,ok.1,?_,?_,?_⟩
  · intro X Y
    change wval n D u X Y = _
    apply Bool.eq_iff_iff.mpr
    simp only [wire.2 X Y,Finset.mem_univ,true_and,incidenceFun,decide_eq_true_eq]
    grind only
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j h
    obtain ⟨bound,hc⟩ := Finset.mem_filter.mp h
    exact ok.2 j (Finset.mem_range.mp bound) hc
  · change D.size=_
    simp [deg] at cost
    omega

end PlaneStars8433.StarConstruction
#print axioms PlaneStars8433.StarConstruction.uniform_upper

namespace PlaneStars8433.Sharp
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.GenericRejection

theorem plane_zero_exact {n q : Nat} (S : Fin n → Finset (Fin n)) (hq : 0<q)
    (order : n=q^2+q+1) (degree : ∀ l, (S l).card=q+1) (thin : Thin S) :
    IsLeast {s : Nat | ∃ C : Circuit, Monotone2 C ∧ ComputesIncidence S C ∧ crosses n C=0 ∧ C.size=s}
      ((q+1)^3) := by
  have identity : n*(q+1)+n = (q+1)^3+1 := by rw [order]; ring
  have value : n*(q+1)+n-1=(q+1)^3 := by omega
  constructor
  · obtain ⟨C,mono,comp,zero,cost⟩ := StarConstruction.uniform_upper (show 0<n by omega) S degree
    exact ⟨C,mono,comp,zero,cost.trans value⟩
  · rintro s ⟨C,mono,comp,zero,rfl⟩
    rw [←value]
    exact plane_zero_lower S C hq order degree thin mono comp zero

end PlaneStars8433.Sharp

#print axioms PlaneStars8433.Sharp.plane_zero_exact
