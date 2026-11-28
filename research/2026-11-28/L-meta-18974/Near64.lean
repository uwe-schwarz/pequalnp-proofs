import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs.MetaComplexityLgpMono

namespace PEqualNP.Outside.L_meta_18974_aux
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[
  ⟨.or, [0,1]⟩,
  ⟨.or, [26,3]⟩,
  ⟨.or, [27,9]⟩,
  ⟨.and, [13,28]⟩,
  ⟨.or, [1,2]⟩,
  ⟨.or, [30,4]⟩,
  ⟨.or, [31,10]⟩,
  ⟨.and, [14,32]⟩,
  ⟨.or, [2,3]⟩,
  ⟨.or, [34,5]⟩,
  ⟨.or, [35,11]⟩,
  ⟨.and, [15,36]⟩,
  ⟨.or, [3,4]⟩,
  ⟨.or, [38,6]⟩,
  ⟨.or, [39,12]⟩,
  ⟨.and, [16,40]⟩,
  ⟨.or, [4,5]⟩,
  ⟨.or, [42,7]⟩,
  ⟨.or, [43,0]⟩,
  ⟨.and, [17,44]⟩,
  ⟨.or, [5,6]⟩,
  ⟨.or, [46,8]⟩,
  ⟨.or, [47,1]⟩,
  ⟨.and, [18,48]⟩,
  ⟨.or, [6,7]⟩,
  ⟨.or, [50,9]⟩,
  ⟨.or, [51,2]⟩,
  ⟨.and, [19,52]⟩,
  ⟨.or, [7,8]⟩,
  ⟨.or, [54,10]⟩,
  ⟨.or, [55,3]⟩,
  ⟨.and, [20,56]⟩,
  ⟨.or, [8,9]⟩,
  ⟨.or, [58,11]⟩,
  ⟨.or, [59,4]⟩,
  ⟨.and, [21,60]⟩,
  ⟨.or, [9,10]⟩,
  ⟨.or, [62,12]⟩,
  ⟨.or, [63,5]⟩,
  ⟨.and, [22,64]⟩,
  ⟨.or, [10,11]⟩,
  ⟨.or, [66,0]⟩,
  ⟨.or, [67,6]⟩,
  ⟨.and, [23,68]⟩,
  ⟨.or, [11,12]⟩,
  ⟨.or, [70,1]⟩,
  ⟨.or, [71,7]⟩,
  ⟨.and, [24,72]⟩,
  ⟨.or, [12,0]⟩,
  ⟨.or, [74,2]⟩,
  ⟨.or, [75,8]⟩,
  ⟨.and, [25,76]⟩,
  ⟨.or, [29,33]⟩,
  ⟨.or, [78,37]⟩,
  ⟨.or, [79,41]⟩,
  ⟨.or, [80,45]⟩,
  ⟨.or, [81,49]⟩,
  ⟨.or, [82,53]⟩,
  ⟨.or, [83,57]⟩,
  ⟨.or, [84,61]⟩,
  ⟨.or, [85,65]⟩,
  ⟨.or, [86,69]⟩,
  ⟨.or, [87,73]⟩,
  ⟨.or, [88,77]⟩], 89⟩

def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def certified (B : ℕ → Bool) : ℕ → List Gate → Prop
  | _, [] => True
  | n, g :: gs => g.inputs.all (fun i => decide (i < n)) = true ∧
      g.op.eval (g.inputs.map B) = B n ∧ certified B (n+1) gs

lemma agrees (B : ℕ → Bool) (gs : List Gate) :
    ∀ (w : List Bool), certified B w.length gs → (∀ i < w.length, w.getD i false = B i) →
    ∀ i < w.length + gs.length, (gs.foldl step w).getD i false = B i := by
  induction gs with
  | nil => intro w _ hw i h; exact hw i (by simpa using h)
  | cons g gs ih =>
    intro w hc hw i hi
    obtain ⟨back, here, more⟩ := hc
    have next : g.op.eval (g.inputs.map fun i => w.getD i false) = B w.length := by
      rw [← here]
      apply congrArg g.op.eval
      exact List.map_congr_left (fun j hj => hw j (of_decide_eq_true (List.all_eq_true.mp back j hj)))
    change (gs.foldl step (step w g)).getD i false = _
    apply ih (step w g) (by simpa [step] using more) _ i (by simp [step]; simp at hi; omega)
    intro j hj
    by_cases h : j < w.length
    · rw [step, List.getD_append _ _ _ _ h]
      exact hw j h
    · have e : j = w.length := by simp [step] at hj; omega
      subst j
      rw [step, List.getD_append_right _ _ _ _ (by omega)]
      simpa using next


def formula (x : Fin 26 → Bool) : Bool :=
  let y0 := GateOp.or.eval [(x 0),(x 1)]
  let y1 := GateOp.or.eval [y0,(x 3)]
  let y2 := GateOp.or.eval [y1,(x 9)]
  let y3 := GateOp.and.eval [(x 13),y2]
  let y4 := GateOp.or.eval [(x 1),(x 2)]
  let y5 := GateOp.or.eval [y4,(x 4)]
  let y6 := GateOp.or.eval [y5,(x 10)]
  let y7 := GateOp.and.eval [(x 14),y6]
  let y8 := GateOp.or.eval [(x 2),(x 3)]
  let y9 := GateOp.or.eval [y8,(x 5)]
  let y10 := GateOp.or.eval [y9,(x 11)]
  let y11 := GateOp.and.eval [(x 15),y10]
  let y12 := GateOp.or.eval [(x 3),(x 4)]
  let y13 := GateOp.or.eval [y12,(x 6)]
  let y14 := GateOp.or.eval [y13,(x 12)]
  let y15 := GateOp.and.eval [(x 16),y14]
  let y16 := GateOp.or.eval [(x 4),(x 5)]
  let y17 := GateOp.or.eval [y16,(x 7)]
  let y18 := GateOp.or.eval [y17,(x 0)]
  let y19 := GateOp.and.eval [(x 17),y18]
  let y20 := GateOp.or.eval [(x 5),(x 6)]
  let y21 := GateOp.or.eval [y20,(x 8)]
  let y22 := GateOp.or.eval [y21,(x 1)]
  let y23 := GateOp.and.eval [(x 18),y22]
  let y24 := GateOp.or.eval [(x 6),(x 7)]
  let y25 := GateOp.or.eval [y24,(x 9)]
  let y26 := GateOp.or.eval [y25,(x 2)]
  let y27 := GateOp.and.eval [(x 19),y26]
  let y28 := GateOp.or.eval [(x 7),(x 8)]
  let y29 := GateOp.or.eval [y28,(x 10)]
  let y30 := GateOp.or.eval [y29,(x 3)]
  let y31 := GateOp.and.eval [(x 20),y30]
  let y32 := GateOp.or.eval [(x 8),(x 9)]
  let y33 := GateOp.or.eval [y32,(x 11)]
  let y34 := GateOp.or.eval [y33,(x 4)]
  let y35 := GateOp.and.eval [(x 21),y34]
  let y36 := GateOp.or.eval [(x 9),(x 10)]
  let y37 := GateOp.or.eval [y36,(x 12)]
  let y38 := GateOp.or.eval [y37,(x 5)]
  let y39 := GateOp.and.eval [(x 22),y38]
  let y40 := GateOp.or.eval [(x 10),(x 11)]
  let y41 := GateOp.or.eval [y40,(x 0)]
  let y42 := GateOp.or.eval [y41,(x 6)]
  let y43 := GateOp.and.eval [(x 23),y42]
  let y44 := GateOp.or.eval [(x 11),(x 12)]
  let y45 := GateOp.or.eval [y44,(x 1)]
  let y46 := GateOp.or.eval [y45,(x 7)]
  let y47 := GateOp.and.eval [(x 24),y46]
  let y48 := GateOp.or.eval [(x 12),(x 0)]
  let y49 := GateOp.or.eval [y48,(x 2)]
  let y50 := GateOp.or.eval [y49,(x 8)]
  let y51 := GateOp.and.eval [(x 25),y50]
  let y52 := GateOp.or.eval [y3,y7]
  let y53 := GateOp.or.eval [y52,y11]
  let y54 := GateOp.or.eval [y53,y15]
  let y55 := GateOp.or.eval [y54,y19]
  let y56 := GateOp.or.eval [y55,y23]
  let y57 := GateOp.or.eval [y56,y27]
  let y58 := GateOp.or.eval [y57,y31]
  let y59 := GateOp.or.eval [y58,y35]
  let y60 := GateOp.or.eval [y59,y39]
  let y61 := GateOp.or.eval [y60,y43]
  let y62 := GateOp.or.eval [y61,y47]
  let y63 := GateOp.or.eval [y62,y51]
  y63

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem witnessCorrect (x : Fin 26 → Bool) : PEqualNP.MetaComplexity.circuitFun 26 witness x = formula x := by
  let y0 := GateOp.or.eval [(x 0),(x 1)]
  let y1 := GateOp.or.eval [y0,(x 3)]
  let y2 := GateOp.or.eval [y1,(x 9)]
  let y3 := GateOp.and.eval [(x 13),y2]
  let y4 := GateOp.or.eval [(x 1),(x 2)]
  let y5 := GateOp.or.eval [y4,(x 4)]
  let y6 := GateOp.or.eval [y5,(x 10)]
  let y7 := GateOp.and.eval [(x 14),y6]
  let y8 := GateOp.or.eval [(x 2),(x 3)]
  let y9 := GateOp.or.eval [y8,(x 5)]
  let y10 := GateOp.or.eval [y9,(x 11)]
  let y11 := GateOp.and.eval [(x 15),y10]
  let y12 := GateOp.or.eval [(x 3),(x 4)]
  let y13 := GateOp.or.eval [y12,(x 6)]
  let y14 := GateOp.or.eval [y13,(x 12)]
  let y15 := GateOp.and.eval [(x 16),y14]
  let y16 := GateOp.or.eval [(x 4),(x 5)]
  let y17 := GateOp.or.eval [y16,(x 7)]
  let y18 := GateOp.or.eval [y17,(x 0)]
  let y19 := GateOp.and.eval [(x 17),y18]
  let y20 := GateOp.or.eval [(x 5),(x 6)]
  let y21 := GateOp.or.eval [y20,(x 8)]
  let y22 := GateOp.or.eval [y21,(x 1)]
  let y23 := GateOp.and.eval [(x 18),y22]
  let y24 := GateOp.or.eval [(x 6),(x 7)]
  let y25 := GateOp.or.eval [y24,(x 9)]
  let y26 := GateOp.or.eval [y25,(x 2)]
  let y27 := GateOp.and.eval [(x 19),y26]
  let y28 := GateOp.or.eval [(x 7),(x 8)]
  let y29 := GateOp.or.eval [y28,(x 10)]
  let y30 := GateOp.or.eval [y29,(x 3)]
  let y31 := GateOp.and.eval [(x 20),y30]
  let y32 := GateOp.or.eval [(x 8),(x 9)]
  let y33 := GateOp.or.eval [y32,(x 11)]
  let y34 := GateOp.or.eval [y33,(x 4)]
  let y35 := GateOp.and.eval [(x 21),y34]
  let y36 := GateOp.or.eval [(x 9),(x 10)]
  let y37 := GateOp.or.eval [y36,(x 12)]
  let y38 := GateOp.or.eval [y37,(x 5)]
  let y39 := GateOp.and.eval [(x 22),y38]
  let y40 := GateOp.or.eval [(x 10),(x 11)]
  let y41 := GateOp.or.eval [y40,(x 0)]
  let y42 := GateOp.or.eval [y41,(x 6)]
  let y43 := GateOp.and.eval [(x 23),y42]
  let y44 := GateOp.or.eval [(x 11),(x 12)]
  let y45 := GateOp.or.eval [y44,(x 1)]
  let y46 := GateOp.or.eval [y45,(x 7)]
  let y47 := GateOp.and.eval [(x 24),y46]
  let y48 := GateOp.or.eval [(x 12),(x 0)]
  let y49 := GateOp.or.eval [y48,(x 2)]
  let y50 := GateOp.or.eval [y49,(x 8)]
  let y51 := GateOp.and.eval [(x 25),y50]
  let y52 := GateOp.or.eval [y3,y7]
  let y53 := GateOp.or.eval [y52,y11]
  let y54 := GateOp.or.eval [y53,y15]
  let y55 := GateOp.or.eval [y54,y19]
  let y56 := GateOp.or.eval [y55,y23]
  let y57 := GateOp.or.eval [y56,y27]
  let y58 := GateOp.or.eval [y57,y31]
  let y59 := GateOp.or.eval [y58,y35]
  let y60 := GateOp.or.eval [y59,y39]
  let y61 := GateOp.or.eval [y60,y43]
  let y62 := GateOp.or.eval [y61,y47]
  let y63 := GateOp.or.eval [y62,y51]
  let table : List Bool := [(x 0), (x 1), (x 2), (x 3), (x 4), (x 5), (x 6), (x 7), (x 8), (x 9), (x 10), (x 11), (x 12), (x 13), (x 14), (x 15), (x 16), (x 17), (x 18), (x 19), (x 20), (x 21), (x 22), (x 23), (x 24), (x 25), y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42, y43, y44, y45, y46, y47, y48, y49, y50, y51, y52, y53, y54, y55, y56, y57, y58, y59, y60, y61, y62, y63]
  let B (i : Nat) := table.getD i false
  have c : certified B 26 witness.gates := by repeat' first | apply And.intro | rfl | trivial
  have inputs : ∀ i < (List.ofFn x).length, (List.ofFn x).getD i false = B i := by
    intro i hi
    have bound : i < 26 := by simpa using hi
    interval_cases i <;> rfl
  have values := agrees B witness.gates (List.ofFn x) (by simpa only [List.length_ofFn] using c) inputs
  change (witness.gates.foldl step (List.ofFn x)).getD 89 false = formula x
  rw [values 89 (by simp only [List.length_ofFn]; decide)]
  rfl

def rowOK (seed : ℕ) : Prop := ∀ x4 ∈ [(1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))],           ∀ (x6 : Fin (13 : ℕ)) (x7 : Bool),             have x8 : Fin (13 : ℕ) → Bool := fun (x8 : Fin (13 : ℕ)) => seed.testBit ↑(x4 * x8 + x6);             have x9 : Fin (13 : ℕ) → Bool := fun (x9 : Fin (13 : ℕ)) => seed.testBit (↑(x4 * x9 + x6) + (13 : ℕ));             PEqualNP.MetaComplexity.circuitFun (26 : ℕ) witness (if x7 = Bool.true then Fin.append (fun (x10 : Fin (13 : ℕ)) => x9 (-x10)) fun (x10 : Fin (13 : ℕ)) => x8 (-x10) else Fin.append x8 x9) = seed.testBit (26 : ℕ)

lemma row0 : rowOK 67117057 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row1 : rowOK 67239937 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row2 : rowOK 67100672 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row3 : rowOK 25018369 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row4 : rowOK 7962627 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row5 : rowOK 24444933 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row6 : rowOK 7405575 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row7 : rowOK 6815755 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row8 : rowOK 23330829 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row9 : rowOK 5799955 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row10 : rowOK 22282261 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row11 : rowOK 21757977 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row12 : rowOK 19988517 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row13 : rowOK 19415081 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row14 : rowOK 6619269 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

lemma row15 : rowOK 2179233 := by
  simp only [rowOK, witnessCorrect, List.forall_mem_cons, List.not_mem_nil, forall_false]
  decide +kernel

theorem nearWitness : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.MetaComplexity.Monotone2 x1 ∧     x1.size ≤ (64 : ℕ) ∧       ∀ x2 ∈ [(67117057 : ℕ), (67239937 : ℕ), (67100672 : ℕ), (25018369 : ℕ), (7962627 : ℕ), (24444933 : ℕ), (7405575 : ℕ), (6815755 : ℕ), (23330829 : ℕ), (5799955 : ℕ), (22282261 : ℕ), (21757977 : ℕ), (19988517 : ℕ), (19415081 : ℕ), (6619269 : ℕ), (2179233 : ℕ)],         ∀ x4 ∈ [(1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))],           ∀ (x6 : Fin (13 : ℕ)) (x7 : Bool),             have x8 : Fin (13 : ℕ) → Bool := fun (x8 : Fin (13 : ℕ)) => x2.testBit ↑(x4 * x8 + x6);             have x9 : Fin (13 : ℕ) → Bool := fun (x9 : Fin (13 : ℕ)) => x2.testBit (↑(x4 * x9 + x6) + (13 : ℕ));             PEqualNP.MetaComplexity.circuitFun (26 : ℕ) x1 (if x7 = Bool.true then Fin.append (fun (x10 : Fin (13 : ℕ)) => x9 (-x10)) fun (x10 : Fin (13 : ℕ)) => x8 (-x10) else Fin.append x8 x9) = x2.testBit (26 : ℕ)) := by
  refine ⟨witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro seed hs
    change rowOK seed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15

end PEqualNP.Outside.L_meta_18974_aux
