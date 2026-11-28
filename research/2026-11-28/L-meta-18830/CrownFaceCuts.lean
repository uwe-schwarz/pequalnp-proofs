import Mathlib

namespace PEqualNP.Outside.CrownFaceCuts

def gate (b : Bool) : BitVec 5 := if b then 1 else 0

def faceCost (a b c d : Bool) : BitVec 5 :=
  if (a && b) || (c && d) then 1 else if a || b || c || d then 2 else 3

def cost (s : BitVec 12) : BitVec 5 :=
  gate (s.getLsbD 0) +
  gate (s.getLsbD 1) +
  gate (s.getLsbD 2) +
  gate (s.getLsbD 3) +
  gate (s.getLsbD 4) +
  gate (s.getLsbD 5) +
  gate (s.getLsbD 6) +
  gate (s.getLsbD 7) +
  gate (s.getLsbD 8) +
  gate (s.getLsbD 9) +
  gate (s.getLsbD 10) +
  gate (s.getLsbD 11) +
  faceCost (s.getLsbD 1) (s.getLsbD 9) (s.getLsbD 2) (s.getLsbD 6) +
  faceCost (s.getLsbD 3) (s.getLsbD 10) (s.getLsbD 4) (s.getLsbD 7) +
  faceCost (s.getLsbD 0) (s.getLsbD 8) (s.getLsbD 2) (s.getLsbD 4) +
  faceCost (s.getLsbD 5) (s.getLsbD 11) (s.getLsbD 6) (s.getLsbD 7) +
  faceCost (s.getLsbD 0) (s.getLsbD 5) (s.getLsbD 1) (s.getLsbD 3) +
  faceCost (s.getLsbD 8) (s.getLsbD 11) (s.getLsbD 9) (s.getLsbD 10)

theorem minimum (s : BitVec 12) : (14 : BitVec 5) ≤ cost s := by
  unfold cost faceCost gate
  bv_decide

theorem attained : cost 212 = 14 := by decide +kernel

end PEqualNP.Outside.CrownFaceCuts
