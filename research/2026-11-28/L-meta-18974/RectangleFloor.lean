import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18974_geometry.Rectangle
abbrev V := Fin 13
def incident (p l : V) := decide (p ∈ PEqualNP.HeptadCover.singerLines3 l)
def edges : Finset (V × V) := Finset.univ.filter (fun e => incident e.1 e.2 = true)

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


private theorem diag : ∀ v : V, incident v v = true := by decide +kernel
private theorem fiftyTwo : edges.card = 52 := by decide +kernel

-- Any nontrivial point subtotal that feeds two stars forces their line centers to coincide.
theorem pointSubtotal (S : Finset V) (h : 1 < S.card) (l m : V)
    (hl : ∀ a ∈ S, incident a l = true) (hm : ∀ a ∈ S, incident a m = true) : l = m := by
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp h
  exact noSquare a b ab l m (hl a ha) (hl b hb) (hm a ha) (hm b hb)

theorem lineSubtotal (S : Finset V) (h : 1 < S.card) (p q : V)
    (hp : ∀ a ∈ S, incident p a = true) (hq : ∀ a ∈ S, incident q a = true) : p = q := by
  by_contra pq
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp h
  exact ab (noSquare p q pq a b (hp a ha) (hq a ha) (hp b hb) (hq b hb))

-- Every rectangle cover incurs at least 64 gates when each rectangle is built as two ORs and one AND.
theorem rectangleFloor (k : Nat) (P Q : Fin k → Finset V)
    (nz : ∀ i, (P i).Nonempty ∧ (Q i).Nonempty)
    (ok : ∀ i, ∀ a ∈ P i, ∀ b ∈ Q i, incident a b = true)
    (cover : ∀ a b, incident a b = true → ∃ i, a ∈ P i ∧ b ∈ Q i) :
    64 ≤ (k-1) + ∑ i, (((P i).card-1) + ((Q i).card-1) + 1) := by
  classical
  let rect (i : Fin k) := (P i) ×ˢ (Q i)
  have all : edges ⊆ Finset.univ.biUnion rect := by
    rintro ⟨a,b⟩ he
    obtain ⟨i,ha,hb⟩ := cover a b (Finset.mem_filter.mp he).2
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_product.mpr ⟨ha,hb⟩⟩
  have count := (Finset.card_le_card all).trans (Finset.card_biUnion_le (s := Finset.univ) (t := rect))
  rw [fiftyTwo] at count
  let hit (i : Fin k) := P i ∩ Q i
  have one (i : Fin k) : (hit i).card ≤ 1 := by
    rcases star (P i) (Q i) (ok i) with h | h
    · exact (Finset.card_le_card Finset.inter_subset_left).trans h
    · exact (Finset.card_le_card Finset.inter_subset_right).trans h
  have total : (Finset.univ : Finset V) ⊆ Finset.univ.biUnion hit := by
    intro v _
    obtain ⟨i,ha,hb⟩ := cover v v (diag v)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨ha,hb⟩⟩
  have minCount := (Finset.card_le_card total).trans
    ((Finset.card_biUnion_le (s := Finset.univ) (t := hit)).trans
      (Finset.sum_le_sum (fun i _ => one i)))
  simp at minCount
  have cost (i : Fin k) : (rect i).card = ((P i).card-1) + ((Q i).card-1) + 1 := by
    have hp := Finset.card_pos.mpr (nz i).1
    have hq := Finset.card_pos.mpr (nz i).2
    rw [show (rect i).card = (P i).card * (Q i).card from Finset.card_product _ _]
    rcases star _ _ (ok i) with a | b
    · rw [show (P i).card = 1 by omega,one_mul]; omega
    · rw [show (Q i).card = 1 by omega,mul_one]; omega
  simp_rw [cost] at count
  omega
end PEqualNP.Outside.L_meta_18974_geometry.Rectangle
