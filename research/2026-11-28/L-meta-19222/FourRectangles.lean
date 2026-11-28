import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19222.FourRectangles

/-- A subset of three possible rectangles, encoded by its incidence mask. -/
abbrev Mask := Fin 8

def comparable (a b : Mask) : Bool :=
  (a.val &&& b.val == a.val) || (a.val &&& b.val == b.val)

/-- Four row signatures cannot be pairwise incomparable on three rectangles. -/
theorem obstruction : ∀ a b c d : Mask,
    comparable a b || comparable a c || comparable a d ||
    comparable b c || comparable b d || comparable c d = true := by
  decide +kernel

end PEqualNP.Outside.L_meta_19222.FourRectangles
