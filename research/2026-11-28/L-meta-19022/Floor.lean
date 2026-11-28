import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19022_aux.Bounds
abbrev V := Fin 13
abbrev Selector := Bool × V × Fin 3
abbrev Test := Fin 8 × Fin 3 × V × Bool
def seeds : List Nat := [7405575, 23330829, 5799955, 22282261, 21757977, 19988517, 19415081, 6619269]
def directions : List V := [1,3,9]
def incident (p l : V) := decide (p ∈ PEqualNP.HeptadCover.singerLines3 l)
def edges : Finset (V × V) := Finset.univ.filter (fun e => incident e.1 e.2 = true)
def pbit (t : Test) (p : V) :=
  let s := directions.getD t.2.1.val 1 * p + t.2.2.1
  (seeds.getD t.1.val 0).testBit (if t.2.2.2 then 13 + (-s).val else s.val)
def lbit (t : Test) (l : V) :=
  let s := directions.getD t.2.1.val 1 * l + t.2.2.1
  (seeds.getD t.1.val 0).testBit (if t.2.2.2 then (-s).val else 13 + s.val)

private def certificates : Array Test := #[(0,0,0,false), (0,0,2,false), (0,0,1,false), (0,0,0,false), (0,0,0,false), (0,0,2,false), (0,0,1,false), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,1,0,false), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,0,1,false), (0,0,0,false), (0,0,9,true), (0,0,0,false), (0,0,1,false), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,0,3,true), (0,0,0,false), (0,1,1,true), (0,1,0,true), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,0,8,true), (0,0,8,true), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,0,2,true), (0,0,2,true), (0,0,0,false), (0,0,0,false), (0,1,4,false), (0,0,0,false), (0,0,0,false), (0,0,7,true), (0,0,7,true), (0,0,7,true), (0,0,0,false), (0,0,3,true), (0,0,2,true), (0,0,1,true), (0,0,1,true), (0,0,1,true), (0,0,0,true), (0,0,0,false), (0,1,1,false), (0,0,0,false), (0,0,0,false), (0,0,6,true), (0,0,6,true), (0,0,6,true), (0,0,0,false), (0,0,2,true), (0,0,1,true), (0,0,0,true), (0,0,0,true), (0,0,0,true), (0,0,8,false), (0,0,0,false), (0,1,0,false), (0,0,0,false), (0,0,0,false), (0,0,5,true), (0,0,5,true), (0,0,5,true), (0,0,0,false), (0,0,1,true), (0,0,0,true), (0,0,0,true), (0,0,0,true), (0,0,7,false), (0,0,7,false), (0,0,0,false), (0,1,0,true), (0,0,0,false), (0,0,0,false), (0,0,4,true), (0,0,4,true), (0,0,4,true), (0,0,0,false), (0,0,0,true), (0,0,0,true), (0,0,7,false), (0,0,6,false), (0,0,6,false), (0,0,6,false), (0,0,0,false), (0,1,5,false), (0,0,0,false), (0,0,0,false), (0,0,3,true), (0,0,3,true), (0,0,3,true), (0,0,0,false), (0,0,8,false), (0,0,7,false), (0,0,6,false), (0,0,5,false), (0,0,5,false), (0,0,5,false), (0,0,0,false), (0,1,2,false), (0,0,0,false), (0,0,0,false), (0,0,2,true), (0,0,2,true), (0,0,2,true), (0,0,0,false), (0,0,0,false), (0,0,6,false), (0,0,5,false), (0,0,4,false), (0,0,4,false), (0,0,4,false), (0,0,0,false), (0,1,0,false), (0,0,0,false), (0,0,0,false), (0,0,1,true), (0,0,1,true), (0,0,1,true), (0,0,0,true), (0,0,0,false), (0,0,5,false), (0,0,4,false), (0,0,3,false), (0,0,3,false), (0,0,3,false), (0,0,0,false), (0,1,0,true), (0,0,0,false), (0,0,0,false), (0,0,0,true), (0,0,0,true), (0,0,3,false), (0,0,2,false), (0,0,0,false), (0,0,4,false), (0,0,3,false), (0,0,2,false), (0,0,2,false), (0,0,2,false), (0,0,0,false), (0,1,6,false), (0,0,0,false), (0,0,0,false), (0,0,4,false), (0,0,3,false), (0,0,2,false), (0,0,1,false), (0,0,0,false), (0,0,3,false), (0,0,2,false), (0,0,1,false), (0,0,1,false), (0,0,1,false), (0,0,0,false), (0,1,3,false), (0,0,0,false), (0,0,0,false)]
private def sample (p l : V) : Test := certificates[13*p.val+l.val]!
theorem excluded : ∀ p l : V, incident p l = false →
    pbit (sample p l) p = true ∧ lbit (sample p l) l = true := by decide +kernel

def selected (s : Selector) (p l : V) := if s.1 then s.2.1 = l else s.2.1 = p
instance (s : Selector) (p l : V) : Decidable (selected s p l) := by unfold selected; split <;> infer_instance

private theorem noSquare : ∀ a b : V, a ≠ b → ∀ c d : V, incident a c = true →
    incident b c = true → incident a d = true → incident b d = true → c = d := by decide +kernel
private theorem star (P Q : Finset V) (ok : ∀ a ∈ P, ∀ b ∈ Q, incident a b = true) :
    P.card ≤ 1 ∨ Q.card ≤ 1 := by
  by_cases h : P.card ≤ 1
  · exact Or.inl h
  · right
    rw [Finset.card_le_one_iff]
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge h)
    intro x y hx hy
    exact noSquare a b ab x y (ok a ha x hx) (ok b hb x hx) (ok a ha y hy) (ok b hb y hy)

private def omitted (side : Bool) (v : V) := edges.filter
    (fun e => if side then v = e.2 else v = e.1)
private theorem four : ∀ side v, (omitted side v).card = 4 := by decide +kernel
private theorem diag : ∀ v : V, incident v v = true := by decide +kernel
private theorem fiftyTwo : edges.card = 52 := by decide +kernel

-- A rectangle first ORs together points, then lines, then ANDs the two results.
theorem rectangleFloor (sel : Fin 9 → Selector) (k : Nat) (P Q : Fin k → Finset V)
    (nz : ∀ i, (P i).Nonempty ∧ (Q i).Nonempty)
    (sound : ∀ i t, ∀ a ∈ P i, ∀ b ∈ Q i, ¬(pbit t a = true ∧ lbit t b = true))
    (cover : ∀ a b, incident a b = true → (¬∃ j, selected (sel j) a b) →
      ∃ i, a ∈ P i ∧ b ∈ Q i) :
    19 ≤ (k-1) + ∑ i, (((P i).card-1) + ((Q i).card-1) + 1) := by
  classical
  let init (j : Fin 9) := omitted (sel j).1 (sel j).2.1
  let rect (i : Fin k) := (P i) ×ˢ (Q i)
  have ok i a (ha : a ∈ P i) b (hb : b ∈ Q i) : incident a b = true := by
    cases h : incident a b with
    | true => rfl
    | false => exact False.elim (sound i (sample a b) a ha b hb (excluded a b h))
  have initBound : (Finset.univ.biUnion init).card ≤ 36 := by
    have h := (Finset.card_biUnion_le (s := Finset.univ) (t := init)).trans
      (Finset.sum_le_sum (fun (j : Fin 9) _ => (four (sel j).1 (sel j).2.1).le))
    simpa using h
  have all : edges ⊆ Finset.univ.biUnion init ∪ Finset.univ.biUnion rect := by
    rintro ⟨a,b⟩ he
    by_cases hx : ∃ j, selected (sel j) a b
    · obtain ⟨j,hj⟩ := hx
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨he,hj⟩⟩)
    · obtain ⟨i,ha,hb⟩ := cover a b (Finset.mem_filter.mp he).2 hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_product.mpr ⟨ha,hb⟩⟩)
  have ec := (Finset.card_le_card all).trans (Finset.card_union_le _ _)
  rw [fiftyTwo] at ec
  have rectSum := Finset.card_biUnion_le (s := Finset.univ) (t := rect)
  have sixteen : 16 ≤ ∑ i, (rect i).card := by omega
  let centers := Finset.univ.image (fun i => (sel i).2.1)
  let hit (i : Fin k) := P i ∩ Q i
  have one (i : Fin k) : (hit i).card ≤ 1 := by
    rcases star (P i) (Q i) (ok i) with h | h
    · exact (Finset.card_le_card Finset.inter_subset_left).trans h
    · exact (Finset.card_le_card Finset.inter_subset_right).trans h
  have total : (Finset.univ : Finset V) ⊆ centers ∪ Finset.univ.biUnion hit := by
    intro v _
    by_cases hx : ∃ j, selected (sel j) v v
    · obtain ⟨j,hj⟩ := hx
      have e : (sel j).2.1 = v := by simpa [selected] using hj
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩)
    · obtain ⟨i,ha,hb⟩ := cover v v (diag v) hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨ha,hb⟩⟩)
  have diagCount := (Finset.card_le_card total).trans (Finset.card_union_le _ _)
  have hitBound := (Finset.card_biUnion_le (s := Finset.univ) (t := hit)).trans
    (Finset.sum_le_sum (fun i _ => one i))
  have nine : centers.card ≤ 9 := by
    simpa [centers] using (Finset.card_image_le :
      (Finset.univ.image (fun i => (sel i).2.1)).card ≤ (Finset.univ : Finset (Fin 9)).card)
  simp at hitBound diagCount
  have minCount : 4 ≤ k := by omega
  have cost (i : Fin k) : (rect i).card = ((P i).card-1) + ((Q i).card-1) + 1 := by
    have hp := Finset.card_pos.mpr (nz i).1
    have hq := Finset.card_pos.mpr (nz i).2
    rw [show (rect i).card = (P i).card * (Q i).card from Finset.card_product _ _]
    rcases star _ _ (ok i) with a | b
    · rw [show (P i).card = 1 by omega,one_mul]; omega
    · rw [show (Q i).card = 1 by omega,mul_one]; omega
  simp_rw [cost] at sixteen
  omega
end PEqualNP.Outside.L_meta_19022_aux.Bounds
