import PEqualNP.Defs

namespace PEqualNP.Outside.PrivateFourCrowns

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

set_option maxRecDepth 16000
set_option maxHeartbeats 0

def C_ : Circuit := ⟨[
  ⟨.or, [0, 20]⟩,
  ⟨.or, [1, 21]⟩,
  ⟨.or, [2, 22]⟩,
  ⟨.or, [3, 23]⟩,
  ⟨.or, [16, 4]⟩,
  ⟨.or, [17, 5]⟩,
  ⟨.or, [18, 6]⟩,
  ⟨.or, [19, 7]⟩,
  ⟨.or, [36, 37]⟩,
  ⟨.or, [38, 39]⟩,
  ⟨.or, [37, 41]⟩,
  ⟨.or, [36, 41]⟩,
  ⟨.or, [40, 39]⟩,
  ⟨.or, [40, 38]⟩,
  ⟨.and, [32, 42]⟩,
  ⟨.and, [33, 43]⟩,
  ⟨.and, [34, 44]⟩,
  ⟨.and, [35, 45]⟩,
  ⟨.or, [46, 47]⟩,
  ⟨.or, [48, 49]⟩,
  ⟨.or, [50, 51]⟩,
  ⟨.or, [8, 28]⟩,
  ⟨.or, [9, 29]⟩,
  ⟨.or, [10, 30]⟩,
  ⟨.or, [11, 31]⟩,
  ⟨.or, [24, 12]⟩,
  ⟨.or, [25, 13]⟩,
  ⟨.or, [26, 14]⟩,
  ⟨.or, [27, 15]⟩,
  ⟨.or, [57, 58]⟩,
  ⟨.or, [59, 60]⟩,
  ⟨.or, [58, 62]⟩,
  ⟨.or, [57, 62]⟩,
  ⟨.or, [61, 60]⟩,
  ⟨.or, [61, 59]⟩,
  ⟨.and, [53, 63]⟩,
  ⟨.and, [54, 64]⟩,
  ⟨.and, [55, 65]⟩,
  ⟨.and, [56, 66]⟩,
  ⟨.or, [67, 68]⟩,
  ⟨.or, [69, 70]⟩,
  ⟨.or, [71, 72]⟩,
  ⟨.or, [52, 73]⟩], 74⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

def response (u v : Fin 16) : Bool :=
  let w0 := decide ((0 : Fin 16) = u)
  let w1 := decide ((1 : Fin 16) = u)
  let w2 := decide ((2 : Fin 16) = u)
  let w3 := decide ((3 : Fin 16) = u)
  let w4 := decide ((4 : Fin 16) = u)
  let w5 := decide ((5 : Fin 16) = u)
  let w6 := decide ((6 : Fin 16) = u)
  let w7 := decide ((7 : Fin 16) = u)
  let w8 := decide ((8 : Fin 16) = u)
  let w9 := decide ((9 : Fin 16) = u)
  let w10 := decide ((10 : Fin 16) = u)
  let w11 := decide ((11 : Fin 16) = u)
  let w12 := decide ((12 : Fin 16) = u)
  let w13 := decide ((13 : Fin 16) = u)
  let w14 := decide ((14 : Fin 16) = u)
  let w15 := decide ((15 : Fin 16) = u)
  let w16 := decide ((0 : Fin 16) = v)
  let w17 := decide ((1 : Fin 16) = v)
  let w18 := decide ((2 : Fin 16) = v)
  let w19 := decide ((3 : Fin 16) = v)
  let w20 := decide ((4 : Fin 16) = v)
  let w21 := decide ((5 : Fin 16) = v)
  let w22 := decide ((6 : Fin 16) = v)
  let w23 := decide ((7 : Fin 16) = v)
  let w24 := decide ((8 : Fin 16) = v)
  let w25 := decide ((9 : Fin 16) = v)
  let w26 := decide ((10 : Fin 16) = v)
  let w27 := decide ((11 : Fin 16) = v)
  let w28 := decide ((12 : Fin 16) = v)
  let w29 := decide ((13 : Fin 16) = v)
  let w30 := decide ((14 : Fin 16) = v)
  let w31 := decide ((15 : Fin 16) = v)
  let w32 := GateOp.or.eval [w0, w20]
  let w33 := GateOp.or.eval [w1, w21]
  let w34 := GateOp.or.eval [w2, w22]
  let w35 := GateOp.or.eval [w3, w23]
  let w36 := GateOp.or.eval [w16, w4]
  let w37 := GateOp.or.eval [w17, w5]
  let w38 := GateOp.or.eval [w18, w6]
  let w39 := GateOp.or.eval [w19, w7]
  let w40 := GateOp.or.eval [w36, w37]
  let w41 := GateOp.or.eval [w38, w39]
  let w42 := GateOp.or.eval [w37, w41]
  let w43 := GateOp.or.eval [w36, w41]
  let w44 := GateOp.or.eval [w40, w39]
  let w45 := GateOp.or.eval [w40, w38]
  let w46 := GateOp.and.eval [w32, w42]
  let w47 := GateOp.and.eval [w33, w43]
  let w48 := GateOp.and.eval [w34, w44]
  let w49 := GateOp.and.eval [w35, w45]
  let w50 := GateOp.or.eval [w46, w47]
  let w51 := GateOp.or.eval [w48, w49]
  let w52 := GateOp.or.eval [w50, w51]
  let w53 := GateOp.or.eval [w8, w28]
  let w54 := GateOp.or.eval [w9, w29]
  let w55 := GateOp.or.eval [w10, w30]
  let w56 := GateOp.or.eval [w11, w31]
  let w57 := GateOp.or.eval [w24, w12]
  let w58 := GateOp.or.eval [w25, w13]
  let w59 := GateOp.or.eval [w26, w14]
  let w60 := GateOp.or.eval [w27, w15]
  let w61 := GateOp.or.eval [w57, w58]
  let w62 := GateOp.or.eval [w59, w60]
  let w63 := GateOp.or.eval [w58, w62]
  let w64 := GateOp.or.eval [w57, w62]
  let w65 := GateOp.or.eval [w61, w60]
  let w66 := GateOp.or.eval [w61, w59]
  let w67 := GateOp.and.eval [w53, w63]
  let w68 := GateOp.and.eval [w54, w64]
  let w69 := GateOp.and.eval [w55, w65]
  let w70 := GateOp.and.eval [w56, w66]
  let w71 := GateOp.or.eval [w67, w68]
  let w72 := GateOp.or.eval [w69, w70]
  let w73 := GateOp.or.eval [w71, w72]
  let w74 := GateOp.or.eval [w52, w73]
  w74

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

private theorem correct (u v : Fin 16) : C_.eval (oneEach u v) = response u v := by
  let w0 := decide ((0 : Fin 16) = u)
  let w1 := decide ((1 : Fin 16) = u)
  let w2 := decide ((2 : Fin 16) = u)
  let w3 := decide ((3 : Fin 16) = u)
  let w4 := decide ((4 : Fin 16) = u)
  let w5 := decide ((5 : Fin 16) = u)
  let w6 := decide ((6 : Fin 16) = u)
  let w7 := decide ((7 : Fin 16) = u)
  let w8 := decide ((8 : Fin 16) = u)
  let w9 := decide ((9 : Fin 16) = u)
  let w10 := decide ((10 : Fin 16) = u)
  let w11 := decide ((11 : Fin 16) = u)
  let w12 := decide ((12 : Fin 16) = u)
  let w13 := decide ((13 : Fin 16) = u)
  let w14 := decide ((14 : Fin 16) = u)
  let w15 := decide ((15 : Fin 16) = u)
  let w16 := decide ((0 : Fin 16) = v)
  let w17 := decide ((1 : Fin 16) = v)
  let w18 := decide ((2 : Fin 16) = v)
  let w19 := decide ((3 : Fin 16) = v)
  let w20 := decide ((4 : Fin 16) = v)
  let w21 := decide ((5 : Fin 16) = v)
  let w22 := decide ((6 : Fin 16) = v)
  let w23 := decide ((7 : Fin 16) = v)
  let w24 := decide ((8 : Fin 16) = v)
  let w25 := decide ((9 : Fin 16) = v)
  let w26 := decide ((10 : Fin 16) = v)
  let w27 := decide ((11 : Fin 16) = v)
  let w28 := decide ((12 : Fin 16) = v)
  let w29 := decide ((13 : Fin 16) = v)
  let w30 := decide ((14 : Fin 16) = v)
  let w31 := decide ((15 : Fin 16) = v)
  let w32 := GateOp.or.eval [w0, w20]
  let w33 := GateOp.or.eval [w1, w21]
  let w34 := GateOp.or.eval [w2, w22]
  let w35 := GateOp.or.eval [w3, w23]
  let w36 := GateOp.or.eval [w16, w4]
  let w37 := GateOp.or.eval [w17, w5]
  let w38 := GateOp.or.eval [w18, w6]
  let w39 := GateOp.or.eval [w19, w7]
  let w40 := GateOp.or.eval [w36, w37]
  let w41 := GateOp.or.eval [w38, w39]
  let w42 := GateOp.or.eval [w37, w41]
  let w43 := GateOp.or.eval [w36, w41]
  let w44 := GateOp.or.eval [w40, w39]
  let w45 := GateOp.or.eval [w40, w38]
  let w46 := GateOp.and.eval [w32, w42]
  let w47 := GateOp.and.eval [w33, w43]
  let w48 := GateOp.and.eval [w34, w44]
  let w49 := GateOp.and.eval [w35, w45]
  let w50 := GateOp.or.eval [w46, w47]
  let w51 := GateOp.or.eval [w48, w49]
  let w52 := GateOp.or.eval [w50, w51]
  let w53 := GateOp.or.eval [w8, w28]
  let w54 := GateOp.or.eval [w9, w29]
  let w55 := GateOp.or.eval [w10, w30]
  let w56 := GateOp.or.eval [w11, w31]
  let w57 := GateOp.or.eval [w24, w12]
  let w58 := GateOp.or.eval [w25, w13]
  let w59 := GateOp.or.eval [w26, w14]
  let w60 := GateOp.or.eval [w27, w15]
  let w61 := GateOp.or.eval [w57, w58]
  let w62 := GateOp.or.eval [w59, w60]
  let w63 := GateOp.or.eval [w58, w62]
  let w64 := GateOp.or.eval [w57, w62]
  let w65 := GateOp.or.eval [w61, w60]
  let w66 := GateOp.or.eval [w61, w59]
  let w67 := GateOp.and.eval [w53, w63]
  let w68 := GateOp.and.eval [w54, w64]
  let w69 := GateOp.and.eval [w55, w65]
  let w70 := GateOp.and.eval [w56, w66]
  let w71 := GateOp.or.eval [w67, w68]
  let w72 := GateOp.or.eval [w69, w70]
  let w73 := GateOp.or.eval [w71, w72]
  let w74 := GateOp.or.eval [w52, w73]
  let values : List Bool := [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16, w17, w18, w19, w20, w21, w22, w23, w24, w25, w26, w27, w28, w29, w30, w31, w32, w33, w34, w35, w36, w37, w38, w39, w40, w41, w42, w43, w44, w45, w46, w47, w48, w49, w50, w51, w52, w53, w54, w55, w56, w57, w58, w59, w60, w61, w62, w63, w64, w65, w66, w67, w68, w69, w70, w71, w72, w73, w74]
  let B (i : ℕ) := values.getD i false
  have c : certified B 32 C_.gates := by repeat' first | apply And.intro | rfl | trivial
  have len : (oneEach u v).length = 32 := by simp [oneEach]
  have inputs : ∀ i < (oneEach u v).length, (oneEach u v).getD i false = B i := by
    intro i hi
    rw [len] at hi
    interval_cases i <;> rfl
  have good := agrees B C_.gates (oneEach u v) (by rwa [len]) inputs
  change (C_.gates.foldl step (oneEach u v)).getD 74 false = _
  rw [good 74 (by rw [len]; decide)]
  rfl

private theorem table : ∀ u v : Fin 16, response u v = decide (u.val / 4 = v.val / 4 ∧ u.val % 4 ≠ v.val % 4) := by decide +kernel

theorem main : PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 16 => decide (u.val / 4 = v.val / 4 ∧ u.val % 4 ≠ v.val % 4)) 43 :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, fun u v => (correct u v).trans (table u v)⟩

end PEqualNP.Outside.PrivateFourCrowns
