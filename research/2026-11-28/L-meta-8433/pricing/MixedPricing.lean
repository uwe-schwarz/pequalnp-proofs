import Mathlib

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
