import PEqualNP.Outside.L_meta_17747
import PEqualNP.Outside.L_meta_17928
import PEqualNP.Outside.L_meta_18392

namespace PEqualNP.Outside.L_meta_17420.CircuitBounds

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.EdgeOwnership
  PEqualNP.MetaComplexity.NestedCover

abbrev G := edgeGraph 11 [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),
  (4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
abbrev U (C : Circuit) := Ustar G C
abbrev emptyT (C : Circuit) := (centreless G C).card
abbrev dirty (C : Circuit) := (junk G C).card
abbrev extra (C : Circuit) := (orN G C \ lam G C).card
abbrev centered (C : Circuit) := (tops G C \ centreless G C).card
abbrev charge (C : Circuit) := 2 * emptyT C + dirty C + extra C

theorem facts (C : Circuit) (small : C.size ≤ 21) (least : IsLeastAO G C)
    (top : TopForm G C) (junk2 : 2 ≤ dirty C) (t : ℕ)
    (balance : charge C = (U C).card + t) (tight : charge C < 2 * (U C).card) :
    3 ≤ (U C).card ∧ centered C + t ≤ 6 ∧
    (∀ K : Finset (Fin 11), IsMinCover (G.deleteEdges ↑(U C)) K → K.card + t ≤ 6) ∧
    1 ≤ extra C ∧ (emptyT C = 0 → 2 ≤ extra C) := by
  have ledger := (PEqualNP.Outside.L_meta_17747 C least top)
  obtain ⟨size, covers, _⟩ := ledger
  change 16 + centered C + 2 * emptyT C + dirty C + extra C ≤ C.size + (U C).card + 1 at size
  have cap : centered C + t ≤ 6 := by unfold charge at balance; omega
  have low : 3 ≤ (U C).card := by
    by_contra! bad
    have u2 : (U C).card = 2 := by unfold charge at tight; omega
    have nil : emptyT C = 0 := by unfold charge at tight; omega
    have emp : centreless G C = ∅ := Finset.card_eq_zero.mp nil
    have bd : dirty C + extra C ≤ 3 := by unfold charge at tight; omega
    exact PEqualNP.Outside.L_meta_17928 C least top small u2 emp junk2 bd
  have ev := PEqualNP.Outside.L_meta_18392 C least top junk2 low
  change (extra C = 0 ∨ extra C = 1 ∧ emptyT C = 0) → 2 * (U C).card ≤ charge C at ev
  have h : ¬(extra C = 0 ∨ extra C = 1 ∧ emptyT C = 0) := fun bad => (Nat.not_le_of_lt tight) (ev bad)
  exact ⟨low, cap, fun K hK => Nat.le_trans (Nat.add_le_add_right (covers K hK) t) cap, by omega, by omega⟩

end PEqualNP.Outside.L_meta_17420.CircuitBounds
