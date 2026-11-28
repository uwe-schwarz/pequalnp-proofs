import Std.Tactic.BVDecide
namespace PEqualNP.Outside.L_meta_18974_geometry.SixCycle
private def run (o0 : Bool) (a0 b0 : BitVec 4) (o1 : Bool) (a1 b1 : BitVec 4) (o2 : Bool) (a2 b2 : BitVec 4) (o3 : Bool) (a3 b3 : BitVec 4) (o4 : Bool) (a4 b4 : BitVec 4) (o5 : Bool) (a5 b5 : BitVec 4) (o6 : Bool) (a6 b6 : BitVec 4) : BitVec 11 :=
  let w0 : BitVec 11 := 581
  let w1 : BitVec 11 := 338
  let w2 : BitVec 11 := 232
  let w3 : BitVec 11 := 1155
  let w4 : BitVec 11 := 1292
  let w5 : BitVec 11 := 1584
  let av0 := if a0 = 0 then w0 else if a0 = 1 then w1 else if a0 = 2 then w2 else if a0 = 3 then w3 else if a0 = 4 then w4 else w5
  let bv0 := if b0 = 0 then w0 else if b0 = 1 then w1 else if b0 = 2 then w2 else if b0 = 3 then w3 else if b0 = 4 then w4 else w5
  let g0 := if o0 then av0 ||| bv0 else av0 &&& bv0
  let av1 := if a1 = 0 then w0 else if a1 = 1 then w1 else if a1 = 2 then w2 else if a1 = 3 then w3 else if a1 = 4 then w4 else if a1 = 5 then w5 else g0
  let bv1 := if b1 = 0 then w0 else if b1 = 1 then w1 else if b1 = 2 then w2 else if b1 = 3 then w3 else if b1 = 4 then w4 else if b1 = 5 then w5 else g0
  let g1 := if o1 then av1 ||| bv1 else av1 &&& bv1
  let av2 := if a2 = 0 then w0 else if a2 = 1 then w1 else if a2 = 2 then w2 else if a2 = 3 then w3 else if a2 = 4 then w4 else if a2 = 5 then w5 else if a2 = 6 then g0 else g1
  let bv2 := if b2 = 0 then w0 else if b2 = 1 then w1 else if b2 = 2 then w2 else if b2 = 3 then w3 else if b2 = 4 then w4 else if b2 = 5 then w5 else if b2 = 6 then g0 else g1
  let g2 := if o2 then av2 ||| bv2 else av2 &&& bv2
  let av3 := if a3 = 0 then w0 else if a3 = 1 then w1 else if a3 = 2 then w2 else if a3 = 3 then w3 else if a3 = 4 then w4 else if a3 = 5 then w5 else if a3 = 6 then g0 else if a3 = 7 then g1 else g2
  let bv3 := if b3 = 0 then w0 else if b3 = 1 then w1 else if b3 = 2 then w2 else if b3 = 3 then w3 else if b3 = 4 then w4 else if b3 = 5 then w5 else if b3 = 6 then g0 else if b3 = 7 then g1 else g2
  let g3 := if o3 then av3 ||| bv3 else av3 &&& bv3
  let av4 := if a4 = 0 then w0 else if a4 = 1 then w1 else if a4 = 2 then w2 else if a4 = 3 then w3 else if a4 = 4 then w4 else if a4 = 5 then w5 else if a4 = 6 then g0 else if a4 = 7 then g1 else if a4 = 8 then g2 else g3
  let bv4 := if b4 = 0 then w0 else if b4 = 1 then w1 else if b4 = 2 then w2 else if b4 = 3 then w3 else if b4 = 4 then w4 else if b4 = 5 then w5 else if b4 = 6 then g0 else if b4 = 7 then g1 else if b4 = 8 then g2 else g3
  let g4 := if o4 then av4 ||| bv4 else av4 &&& bv4
  let av5 := if a5 = 0 then w0 else if a5 = 1 then w1 else if a5 = 2 then w2 else if a5 = 3 then w3 else if a5 = 4 then w4 else if a5 = 5 then w5 else if a5 = 6 then g0 else if a5 = 7 then g1 else if a5 = 8 then g2 else if a5 = 9 then g3 else g4
  let bv5 := if b5 = 0 then w0 else if b5 = 1 then w1 else if b5 = 2 then w2 else if b5 = 3 then w3 else if b5 = 4 then w4 else if b5 = 5 then w5 else if b5 = 6 then g0 else if b5 = 7 then g1 else if b5 = 8 then g2 else if b5 = 9 then g3 else g4
  let g5 := if o5 then av5 ||| bv5 else av5 &&& bv5
  let av6 := if a6 = 0 then w0 else if a6 = 1 then w1 else if a6 = 2 then w2 else if a6 = 3 then w3 else if a6 = 4 then w4 else if a6 = 5 then w5 else if a6 = 6 then g0 else if a6 = 7 then g1 else if a6 = 8 then g2 else if a6 = 9 then g3 else if a6 = 10 then g4 else g5
  let bv6 := if b6 = 0 then w0 else if b6 = 1 then w1 else if b6 = 2 then w2 else if b6 = 3 then w3 else if b6 = 4 then w4 else if b6 = 5 then w5 else if b6 = 6 then g0 else if b6 = 7 then g1 else if b6 = 8 then g2 else if b6 = 9 then g3 else if b6 = 10 then g4 else g5
  let g6 := if o6 then av6 ||| bv6 else av6 &&& bv6
  g6

set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem excludesSeven (o0 : Bool) (a0 b0 : BitVec 4) (o1 : Bool) (a1 b1 : BitVec 4) (o2 : Bool) (a2 b2 : BitVec 4) (o3 : Bool) (a3 b3 : BitVec 4) (o4 : Bool) (a4 b4 : BitVec 4) (o5 : Bool) (a5 b5 : BitVec 4) (o6 : Bool) (a6 b6 : BitVec 4)
    (s0 : a0 < b0)
    (r0 : b0 < 6)
    (s1 : a1 < b1)
    (r1 : b1 < 7)
    (u1 : b0 ≤ b1)
    (s2 : a2 < b2)
    (r2 : b2 < 8)
    (u2 : b1 ≤ b2)
    (s3 : a3 < b3)
    (r3 : b3 < 9)
    (u3 : b2 ≤ b3)
    (s4 : a4 < b4)
    (r4 : b4 < 10)
    (u4 : b3 ≤ b4)
    (s5 : a5 < b5)
    (r5 : b5 < 11)
    (u5 : b4 ≤ b5)
    (s6 : a6 < b6)
    (r6 : b6 < 12)
    (u6 : b5 ≤ b6)
    (used0 : a0 = 0 ∨ b0 = 0 ∨ a1 = 0 ∨ b1 = 0 ∨ a2 = 0 ∨ b2 = 0 ∨ a3 = 0 ∨ b3 = 0 ∨ a4 = 0 ∨ b4 = 0 ∨ a5 = 0 ∨ b5 = 0 ∨ a6 = 0 ∨ b6 = 0)
    (used1 : a0 = 1 ∨ b0 = 1 ∨ a1 = 1 ∨ b1 = 1 ∨ a2 = 1 ∨ b2 = 1 ∨ a3 = 1 ∨ b3 = 1 ∨ a4 = 1 ∨ b4 = 1 ∨ a5 = 1 ∨ b5 = 1 ∨ a6 = 1 ∨ b6 = 1)
    (used2 : a0 = 2 ∨ b0 = 2 ∨ a1 = 2 ∨ b1 = 2 ∨ a2 = 2 ∨ b2 = 2 ∨ a3 = 2 ∨ b3 = 2 ∨ a4 = 2 ∨ b4 = 2 ∨ a5 = 2 ∨ b5 = 2 ∨ a6 = 2 ∨ b6 = 2)
    (used3 : a0 = 3 ∨ b0 = 3 ∨ a1 = 3 ∨ b1 = 3 ∨ a2 = 3 ∨ b2 = 3 ∨ a3 = 3 ∨ b3 = 3 ∨ a4 = 3 ∨ b4 = 3 ∨ a5 = 3 ∨ b5 = 3 ∨ a6 = 3 ∨ b6 = 3)
    (used4 : a0 = 4 ∨ b0 = 4 ∨ a1 = 4 ∨ b1 = 4 ∨ a2 = 4 ∨ b2 = 4 ∨ a3 = 4 ∨ b3 = 4 ∨ a4 = 4 ∨ b4 = 4 ∨ a5 = 4 ∨ b5 = 4 ∨ a6 = 4 ∨ b6 = 4)
    (used5 : a0 = 5 ∨ b0 = 5 ∨ a1 = 5 ∨ b1 = 5 ∨ a2 = 5 ∨ b2 = 5 ∨ a3 = 5 ∨ b3 = 5 ∨ a4 = 5 ∨ b4 = 5 ∨ a5 = 5 ∨ b5 = 5 ∨ a6 = 5 ∨ b6 = 5)
    (used6 : a1 = 6 ∨ b1 = 6 ∨ a2 = 6 ∨ b2 = 6 ∨ a3 = 6 ∨ b3 = 6 ∨ a4 = 6 ∨ b4 = 6 ∨ a5 = 6 ∨ b5 = 6 ∨ a6 = 6 ∨ b6 = 6)
    (used7 : a2 = 7 ∨ b2 = 7 ∨ a3 = 7 ∨ b3 = 7 ∨ a4 = 7 ∨ b4 = 7 ∨ a5 = 7 ∨ b5 = 7 ∨ a6 = 7 ∨ b6 = 7)
    (used8 : a3 = 8 ∨ b3 = 8 ∨ a4 = 8 ∨ b4 = 8 ∨ a5 = 8 ∨ b5 = 8 ∨ a6 = 8 ∨ b6 = 8)
    (used9 : a4 = 9 ∨ b4 = 9 ∨ a5 = 9 ∨ b5 = 9 ∨ a6 = 9 ∨ b6 = 9)
    (used10 : a5 = 10 ∨ b5 = 10 ∨ a6 = 10 ∨ b6 = 10)
    (used11 : a6 = 11 ∨ b6 = 11)
    : run o0 a0 b0 o1 a1 b1 o2 a2 b2 o3 a3 b3 o4 a4 b4 o5 a5 b5 o6 a6 b6 ≠ 63 := by
  unfold run
  bv_decide (config := { timeout := 110 })
end PEqualNP.Outside.L_meta_18974_geometry.SixCycle
