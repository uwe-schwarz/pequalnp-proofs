import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open PEqualNP.CircuitLowerBounds in
def PEqualNP.Outside.L_meta_18878_29.W : Circuit := ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [17, 8]⟩, ⟨GateOp.or, [18, 12]⟩, ⟨GateOp.and, [19, 0]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [21, 10]⟩, ⟨GateOp.or, [22, 14]⟩, ⟨GateOp.and, [23, 1]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [25, 11]⟩, ⟨GateOp.or, [26, 15]⟩, ⟨GateOp.and, [27, 2]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [29, 12]⟩, ⟨GateOp.or, [30, 16]⟩, ⟨GateOp.and, [31, 3]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [33, 13]⟩, ⟨GateOp.or, [34, 14]⟩, ⟨GateOp.and, [35, 4]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [37, 15]⟩, ⟨GateOp.or, [38, 16]⟩, ⟨GateOp.and, [39, 5]⟩, ⟨GateOp.or, [20, 24]⟩, ⟨GateOp.or, [41, 28]⟩, ⟨GateOp.or, [42, 32]⟩, ⟨GateOp.or, [43, 36]⟩, ⟨GateOp.or, [44, 40]⟩], 45⟩


namespace PEqualNP.Outside.L_meta_18878_29
open PEqualNP.CircuitLowerBounds
def F (x : Fin 17 → Bool) : Bool := ((((((((((x 6) || (x 7)) || (x 8)) || (x 12)) && (x 0)) || (((((x 7) || (x 9)) || (x 10)) || (x 14)) && (x 1))) || (((((x 8) || (x 10)) || (x 11)) || (x 15)) && (x 2))) || (((((x 9) || (x 11)) || (x 12)) || (x 16)) && (x 3))) || (((((x 6) || (x 11)) || (x 13)) || (x 14)) && (x 4))) || (((((x 7) || (x 13)) || (x 15)) || (x 16)) && (x 5)))

theorem ev (x : Fin 17 → Bool) : W.eval (List.ofFn x) = F x := by
  have hl : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 14, x 15, x 16] := by simp [List.ofFn_succ]
  rw [hl]
  simp only [W, F, Circuit.eval, Circuit.wires, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, GateOp.eval, List.any_cons, List.any_nil, List.all_cons, List.all_nil, id, Bool.or_false, Bool.and_true]
end PEqualNP.Outside.L_meta_18878_29

theorem PEqualNP.Outside.L_meta_18878_29 : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.MetaComplexity.Monotone2 x1 ∧     x1.output < (17 : ℕ) + x1.size ∧       x1.size ≤ (29 : ℕ) ∧         (∀ x2 ∈ [(65 : ℕ), (80 : ℕ), (129 : ℕ), (130 : ℕ), (160 : ℕ), (257 : ℕ), (260 : ℕ), (514 : ℕ), (520 : ℕ), (1026 : ℕ), (1028 : ℕ), (2052 : ℕ), (2056 : ℕ), (2064 : ℕ), (4097 : ℕ), (4104 : ℕ), (8208 : ℕ), (8224 : ℕ), (16386 : ℕ), (16400 : ℕ), (32772 : ℕ), (32800 : ℕ), (65544 : ℕ), (65568 : ℕ)], x1.eval (List.ofFn fun (x4 : Fin (17 : ℕ)) => x2.testBit ↑x4) = Bool.true) ∧           ∀ (x2 : Fin (153 : ℕ)),             x1.eval                 (have x3 : ℕ := [(281543717167105 : ℕ), (651160092454932 : ℕ), (985600698181675 : ℕ), (1267221783511097 : ℕ), (1760052214155338 : ℕ), (2305685010485361 : ℕ), (2692893580236939 : ℕ), (3537610689826982 : ℕ), (4523391793434826 : ℕ), (4875373125320963 : ℕ), (5790441807626534 : ℕ), (6265860495411532 : ℕ), (7110594856223088 : ℕ), (9081967958958530 : ℕ), (9346005670588934 : ℕ), (10437219664876067 : ℕ), (11264241484087890 : ℕ), (11968461732612741 : ℕ), (13569900619899585 : ℕ), (14115679579419397 : ℕ), (18022236323324712 : ℕ), (18269601219499016 : ℕ), (18692019943695382 : ℕ), (19501647178892338 : ℕ), (20698483063532672 : ℕ), (21472925960184992 : ℕ), (23672903176834307 : ℕ), (25907935866160450 : ℕ), (27597954511547904 : ℕ), (31556677642882593 : ℕ), (7654115080 : ℕ)].getD (↑x2 / (5 : ℕ)) (0 : ℕ) >>> ((11 : ℕ) * (↑x2 % (5 : ℕ))) % (2048 : ℕ);                 List.ofFn fun (x4 : Fin (17 : ℕ)) => if ↑x4 < (6 : ℕ) then Decidable.decide ([(71 : ℕ), (282 : ℕ), (564 : ℕ), (1128 : ℕ), (417 : ℕ), (1666 : ℕ)].getD ↑x4 (0 : ℕ) &&& x3 = (0 : ℕ)) else x3.testBit (↑x4 - (6 : ℕ))) =               Bool.false) := by
  refine ⟨L_meta_18878_29.W, by simp [MetaComplexity.Monotone2, L_meta_18878_29.W], by decide, by decide, ?_, ?_⟩
  · simp_rw [L_meta_18878_29.ev]
    decide
  · simp_rw [L_meta_18878_29.ev]
    decide
