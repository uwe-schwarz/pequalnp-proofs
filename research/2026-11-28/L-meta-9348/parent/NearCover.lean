import PEqualNP.Defs

namespace PlaneCover9348

def rows : List Nat := [1179809, 262467, 524934, 1049868, 2585, 5170, 10340, 20680, 41360, 82720, 165440, 330880, 661760, 1323520, 549889, 1099778, 102405, 204810, 409620, 819240, 1638480]

def rectangles : List (Nat × Nat) := [(41366, 197664), (67632, 1728832), (102917, 271448), (133024, 1837061), (141955, 557076), (222208, 2480), (282722, 1147528), (428296, 528993), (525327, 96272), (581680, 197060), (655428, 1070353), (1064192, 16431), (1065560, 430210), (1900673, 12034)]

def isZero (i j : Fin 21) : Bool := !((rows.getD i.val 0).testBit j.val)

def covered (i j : Fin 21) : Bool :=
  rectangles.any fun r => r.1.testBit i.val && r.2.testBit j.val

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem fourteen_near :
    rectangles.length = 14 ∧ ∀ i j : Fin 21,
      covered i j = (isZero i j && !((i == 2 && j == 15) || (i == 6 && j == 19))) := by
  decide +kernel

example : isZero 2 15 && isZero 6 19 := by decide +kernel

end PlaneCover9348
