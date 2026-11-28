import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17641_private
open Finset

abbrev Point := Fin 13
abbrev Line := Fin 6

def masks : List Nat := [523, 2092, 354, 708, 6274, 4357]
def incident (p : Point) (l : Line) : Bool := (masks.getD l.val 0).testBit p.val

def forcedPoints (centres : Finset Line) : Finset Point :=
  univ.filter fun p => ∃ l : Line, l ∉ centres ∧ incident p l

def starCost (centres : Finset Line) : Nat :=
  24 + centres.card + (forcedPoints centres).card - 1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem centre_costs :
    (∀ centres : Finset Line, 29 ≤ starCost centres) ∧ starCost univ = 29 ∧
    (∀ centres : Finset Line, centres ≠ univ → 32 ≤ starCost centres) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem star_intersections :
    (∀ l k : Line, l ≠ k →
      (univ.filter (fun p : Point => incident p l && incident p k)).card = 1) ∧
    (∀ l : Line, incident 1 l = !incident 2 l) ∧
    (∑ l : Line, (univ.filter (fun p : Point => incident p l)).card) = 24 := by
  decide +kernel

end PEqualNP.Outside.L_meta_17641_private
