import Mathlib.Data.Fintype.Powerset
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18683_aux
namespace Rectangles
abbrev V := Fin 11
def edges : Finset (V × V) :=
  {(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),
   (4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)}
def orderPair (a b : V) : V × V := if a ≤ b then (a,b) else (b,a)
def adj (a b : V) : Bool := decide (orderPair a b ∈ edges)
private lemma noSquare : ∀ a b : V, a ≠ b → ∀ c d : V,
    adj a c = true → adj b c = true → adj a d = true → adj b d = true → c = d := by
  decide +kernel

private lemma star (P Q : Finset V) (h : ∀ p ∈ P, ∀ q ∈ Q, adj p q = true) :
    P.card ≤ 1 ∨ Q.card ≤ 1 := by
  by_cases hp : P.card ≤ 1
  · exact Or.inl hp
  · right
    obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hp)
    rw [Finset.card_le_one_iff]
    intro c d hc hd
    exact noSquare a b ab c d (h a ha c hc) (h b hb c hc) (h a ha d hd) (h b hb d hd)

private lemma finiteCover : ∀ S : Finset V,
    (∀ e ∈ edges, e.1 ∈ S ∨ e.2 ∈ S) → 7 ≤ S.card := by
  set_option maxRecDepth 32768 in
    set_option maxHeartbeats 8000000 in decide +kernel

-- Each rectangle costs one AND plus the OR trees for its two sides.
-- Combining the k rectangle outputs requires another k - 1 ORs.
theorem rectangleGateFloor (k : Nat) (P Q : Fin k → Finset V)
    (nonempty : ∀ i, (P i).Nonempty ∧ (Q i).Nonempty)
    (sound : ∀ i, ∀ a ∈ P i, ∀ b ∈ Q i, adj a b = true)
    (cover : ∀ e ∈ edges, ∃ i a, a ∈ P i ∧ ∃ b ∈ Q i, orderPair a b = e) :
    22 ≤ (k-1) + ∑ i, (((P i).card-1) + ((Q i).card-1) + 1) := by
  classical
  let rect (i : Fin k) := (P i) ×ˢ (Q i)
  let image (i : Fin k) := (rect i).image (fun e => orderPair e.1 e.2)
  have allEdges : edges ⊆ Finset.univ.biUnion image := by
    intro e he
    obtain ⟨i,a,ha,b,hb,hab⟩ := cover e he
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩⟩
  have cardEdges : edges.card = 16 := by decide
  have weight : 16 ≤ ∑ i, (rect i).card := by
    rw [← cardEdges]
    exact (Finset.card_le_card allEdges).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun i _ => Finset.card_image_le)))
  have centered (i : Fin k) : ∃ c : V, ∀ a ∈ P i, ∀ b ∈ Q i, c = a ∨ c = b := by
    rcases star _ _ (sound i) with h | h
    · obtain ⟨c,hc⟩ := (nonempty i).1
      exact ⟨c,fun _ ha _ _ => Or.inl (Finset.card_le_one_iff.mp h hc ha)⟩
    · obtain ⟨c,hc⟩ := (nonempty i).2
      exact ⟨c,fun _ _ _ hb => Or.inr (Finset.card_le_one_iff.mp h hc hb)⟩
  choose center center_ok using centered
  let S := Finset.univ.image center
  have isCover : ∀ e ∈ edges, e.1 ∈ S ∨ e.2 ∈ S := by
    intro e he
    obtain ⟨i,a,ha,b,hb,h⟩ := cover e he
    have mem : center i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [←h]
    rcases center_ok i a ha b hb with eq | eq <;> rw [eq] at mem <;>
      unfold orderPair <;> split <;> simp_all
  have count : 7 ≤ k := by
    exact (finiteCover S isCover).trans (by simpa [S] using
      (Finset.card_image_le : (Finset.univ.image center).card ≤ (Finset.univ : Finset (Fin k)).card))
  have term (i : Fin k) : (rect i).card = ((P i).card-1) + ((Q i).card-1) + 1 := by
    have hp := Finset.card_pos.mpr (nonempty i).1
    have hq := Finset.card_pos.mpr (nonempty i).2
    rw [show (rect i).card = (P i).card * (Q i).card from Finset.card_product _ _]
    rcases star _ _ (sound i) with a | b
    · rw [show (P i).card = 1 by omega,one_mul]; omega
    · rw [show (Q i).card = 1 by omega,mul_one]; omega
  simp_rw [term] at weight
  omega
end Rectangles
end PEqualNP.Outside.L_meta_18683_aux
