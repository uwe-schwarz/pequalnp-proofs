import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19022_aux
open PEqualNP.CircuitLowerBounds

def selectors : Fin 9 → Bool × Fin 13 × Fin 3 :=
  ![(true,1,0), (true,2,0), (true,3,0), (true,5,0), (true,6,0), (true,7,0), (true,8,0), (true,9,0), (true,11,0)]

def witness : Circuit :=
  ⟨[⟨.or, [0,1]⟩, ⟨.or, [53,3]⟩, ⟨.or, [54,9]⟩, ⟨.and, [55,13]⟩, ⟨.or, [12,0]⟩, ⟨.or, [57,2]⟩, ⟨.or, [58,8]⟩, ⟨.and, [59,25]⟩, ⟨.or, [10,11]⟩, ⟨.or, [61,0]⟩, ⟨.or, [62,6]⟩, ⟨.and, [63,23]⟩, ⟨.or, [4,5]⟩, ⟨.or, [65,7]⟩, ⟨.or, [66,0]⟩, ⟨.and, [67,17]⟩, ⟨.or, [56,60]⟩, ⟨.or, [69,64]⟩, ⟨.or, [70,68]⟩], 71⟩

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

def formula (x : Fin 53 → Bool) : Bool :=
  let y0 := GateOp.or.eval [(x 0),(x 1)]
  let y1 := GateOp.or.eval [y0,(x 3)]
  let y2 := GateOp.or.eval [y1,(x 9)]
  let y3 := GateOp.and.eval [y2,(x 13)]
  let y4 := GateOp.or.eval [(x 12),(x 0)]
  let y5 := GateOp.or.eval [y4,(x 2)]
  let y6 := GateOp.or.eval [y5,(x 8)]
  let y7 := GateOp.and.eval [y6,(x 25)]
  let y8 := GateOp.or.eval [(x 10),(x 11)]
  let y9 := GateOp.or.eval [y8,(x 0)]
  let y10 := GateOp.or.eval [y9,(x 6)]
  let y11 := GateOp.and.eval [y10,(x 23)]
  let y12 := GateOp.or.eval [(x 4),(x 5)]
  let y13 := GateOp.or.eval [y12,(x 7)]
  let y14 := GateOp.or.eval [y13,(x 0)]
  let y15 := GateOp.and.eval [y14,(x 17)]
  let y16 := GateOp.or.eval [y3,y7]
  let y17 := GateOp.or.eval [y16,y11]
  let y18 := GateOp.or.eval [y17,y15]
  y18

theorem witnessCorrect (x : Fin 53 → Bool) : PEqualNP.MetaComplexity.circuitFun 53 witness x = formula x := by
  let y0 := GateOp.or.eval [(x 0),(x 1)]
  let y1 := GateOp.or.eval [y0,(x 3)]
  let y2 := GateOp.or.eval [y1,(x 9)]
  let y3 := GateOp.and.eval [y2,(x 13)]
  let y4 := GateOp.or.eval [(x 12),(x 0)]
  let y5 := GateOp.or.eval [y4,(x 2)]
  let y6 := GateOp.or.eval [y5,(x 8)]
  let y7 := GateOp.and.eval [y6,(x 25)]
  let y8 := GateOp.or.eval [(x 10),(x 11)]
  let y9 := GateOp.or.eval [y8,(x 0)]
  let y10 := GateOp.or.eval [y9,(x 6)]
  let y11 := GateOp.and.eval [y10,(x 23)]
  let y12 := GateOp.or.eval [(x 4),(x 5)]
  let y13 := GateOp.or.eval [y12,(x 7)]
  let y14 := GateOp.or.eval [y13,(x 0)]
  let y15 := GateOp.and.eval [y14,(x 17)]
  let y16 := GateOp.or.eval [y3,y7]
  let y17 := GateOp.or.eval [y16,y11]
  let y18 := GateOp.or.eval [y17,y15]
  let table : List Bool := [(x 0), (x 1), (x 2), (x 3), (x 4), (x 5), (x 6), (x 7), (x 8), (x 9), (x 10), (x 11), (x 12), (x 13), (x 14), (x 15), (x 16), (x 17), (x 18), (x 19), (x 20), (x 21), (x 22), (x 23), (x 24), (x 25), (x 26), (x 27), (x 28), (x 29), (x 30), (x 31), (x 32), (x 33), (x 34), (x 35), (x 36), (x 37), (x 38), (x 39), (x 40), (x 41), (x 42), (x 43), (x 44), (x 45), (x 46), (x 47), (x 48), (x 49), (x 50), (x 51), (x 52), y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18]
  let B (i : Nat) := table.getD i false
  have c : certified B 53 witness.gates := by repeat' first | apply And.intro | rfl | trivial
  have inputs : ∀ i < (List.ofFn x).length, (List.ofFn x).getD i false = B i := by
    intro i hi
    have bound : i < 53 := by simpa using hi
    interval_cases i <;> rfl
  have values := agrees B witness.gates (List.ofFn x) (by simpa only [List.length_ofFn] using c) inputs
  change (witness.gates.foldl step (List.ofFn x)).getD 71 false = formula x
  rw [values 71 (by simp only [List.length_ofFn]; decide)]
  rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
theorem nearWitness : (have x1 : List (Fin (13 : ℕ)) := [(1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))]; ∃ (x2 : Fin (9 : ℕ) → Bool × Fin (13 : ℕ) × Fin (3 : ℕ)) (x3 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.MetaComplexity.Monotone2 x3 ∧     x3.size ≤ (19 : ℕ) ∧       have x4 : (Fin (13 : ℕ) → Bool) → (Fin (13 : ℕ) → Bool) → Fin (53 : ℕ) → Bool := fun (x4 x5 : Fin (13 : ℕ) → Bool) (x6 : Fin (53 : ℕ)) =>         if ↑x6 < (13 : ℕ) then x4 (Fin.ofNat (13 : ℕ) ↑x6)         else           if ↑x6 < (26 : ℕ) then x5 (Fin.ofNat (13 : ℕ) (↑x6 - (13 : ℕ)))           else             have x7 : ℕ := ↑x6 - (26 : ℕ);             have x8 : Bool × Fin (13 : ℕ) × Fin (3 : ℕ) := x2 (Fin.ofNat (9 : ℕ) (x7 / (3 : ℕ)));             have x9 : Fin (13 : ℕ) := x1.getD ↑x8.2.2 (1 : Fin (13 : ℕ));             have x10 : Fin (13 : ℕ) → Bool := fun (x10 : Fin (13 : ℕ)) => if x8.1 = Bool.true then x4 (x8.2.1 + x10) else x5 (x8.2.1 - x10);             have x11 : Bool := x10 (0 : Fin (13 : ℕ)) || x10 x9;             have x12 : Bool := x10 ((3 : Fin (13 : ℕ)) * x9) || x10 ((9 : Fin (13 : ℕ)) * x9);             if x7 % (3 : ℕ) = (0 : ℕ) then x11 else if x7 % (3 : ℕ) = (1 : ℕ) then x12 else x11 || x12;       (∀ (x5 x6 : Fin (13 : ℕ)), x5 ∈ PEqualNP.HeptadCover.singerLines3 x6 → (¬∃ (x8 : Fin (9 : ℕ)), if (x2 x8).1 = Bool.true then (x2 x8).2.1 = x6 else (x2 x8).2.1 = x5) → PEqualNP.MetaComplexity.circuitFun (53 : ℕ) x3 (x4 (fun (x9 : Fin (13 : ℕ)) => x9 == x5) fun (x9 : Fin (13 : ℕ)) => x9 == x6) = Bool.true) ∧ ∀ x5 ∈ [(7405575 : ℕ), (23330829 : ℕ), (5799955 : ℕ), (22282261 : ℕ), (21757977 : ℕ), (19988517 : ℕ), (19415081 : ℕ), (6619269 : ℕ)], ∀ x7 ∈ x1, ∀ (x9 : Fin (13 : ℕ)) (x10 : Bool), PEqualNP.MetaComplexity.circuitFun (53 : ℕ) x3 (x4 (fun (x11 : Fin (13 : ℕ)) => x5.testBit (if x10 = Bool.true then (13 : ℕ) + ↑(-(x7 * x11 + x9)) else ↑(x7 * x11 + x9))) fun (x11 : Fin (13 : ℕ)) => x5.testBit (if x10 = Bool.true then ↑(-(x7 * x11 + x9)) else (13 : ℕ) + ↑(x7 * x11 + x9))) = Bool.false) := by
  refine ⟨selectors,witness,?_,by decide,?_,?_⟩
  · intro g hg
    simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by first | exact Or.inl rfl | exact Or.inr rfl, by decide⟩
  · simp only [witnessCorrect]
    decide +kernel
  · simp only [witnessCorrect]
    decide +kernel

end PEqualNP.Outside.L_meta_19022_aux

namespace PEqualNP.Outside.L_meta_19022_aux.Bounds
abbrev V := Fin 13
abbrev Selector := Bool × V × Fin 3
abbrev Test := Fin 8 × Fin 3 × V × Bool
def seeds : List Nat := [7405575, 23330829, 5799955, 22282261, 21757977, 19988517, 19415081, 6619269]
def directions : List V := [1,3,9]
def incident (p l : V) := decide (p ∈ PEqualNP.HeptadCover.singerLines3 l)
def edges : Finset (V × V) := Finset.univ.filter (fun e => incident e.1 e.2 = true)
def pbit (t : Test) (p : V) :=
  let s := directions.getD t.2.1.val 1 * p + t.2.2.1
  (seeds.getD t.1.val 0).testBit (if t.2.2.2 then 13 + (-s).val else s.val)
def lbit (t : Test) (l : V) :=
  let s := directions.getD t.2.1.val 1 * l + t.2.2.1
  (seeds.getD t.1.val 0).testBit (if t.2.2.2 then (-s).val else 13 + s.val)

private def certificates : Array Test := #[(0,0,0,false), (0,0,2,false), (0,0,1,false), (0,0,0,false), (0,0,0,false), (0,0,2,false), (0,0,1,false), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,1,0,false), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,0,1,false), (0,0,0,false), (0,0,9,true), (0,0,0,false), (0,0,1,false), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,0,3,true), (0,0,0,false), (0,1,1,true), (0,1,0,true), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,0,8,true), (0,0,8,true), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,0,0,false), (0,0,2,true), (0,0,2,true), (0,0,0,false), (0,0,0,false), (0,1,4,false), (0,0,0,false), (0,0,0,false), (0,0,7,true), (0,0,7,true), (0,0,7,true), (0,0,0,false), (0,0,3,true), (0,0,2,true), (0,0,1,true), (0,0,1,true), (0,0,1,true), (0,0,0,true), (0,0,0,false), (0,1,1,false), (0,0,0,false), (0,0,0,false), (0,0,6,true), (0,0,6,true), (0,0,6,true), (0,0,0,false), (0,0,2,true), (0,0,1,true), (0,0,0,true), (0,0,0,true), (0,0,0,true), (0,0,8,false), (0,0,0,false), (0,1,0,false), (0,0,0,false), (0,0,0,false), (0,0,5,true), (0,0,5,true), (0,0,5,true), (0,0,0,false), (0,0,1,true), (0,0,0,true), (0,0,0,true), (0,0,0,true), (0,0,7,false), (0,0,7,false), (0,0,0,false), (0,1,0,true), (0,0,0,false), (0,0,0,false), (0,0,4,true), (0,0,4,true), (0,0,4,true), (0,0,0,false), (0,0,0,true), (0,0,0,true), (0,0,7,false), (0,0,6,false), (0,0,6,false), (0,0,6,false), (0,0,0,false), (0,1,5,false), (0,0,0,false), (0,0,0,false), (0,0,3,true), (0,0,3,true), (0,0,3,true), (0,0,0,false), (0,0,8,false), (0,0,7,false), (0,0,6,false), (0,0,5,false), (0,0,5,false), (0,0,5,false), (0,0,0,false), (0,1,2,false), (0,0,0,false), (0,0,0,false), (0,0,2,true), (0,0,2,true), (0,0,2,true), (0,0,0,false), (0,0,0,false), (0,0,6,false), (0,0,5,false), (0,0,4,false), (0,0,4,false), (0,0,4,false), (0,0,0,false), (0,1,0,false), (0,0,0,false), (0,0,0,false), (0,0,1,true), (0,0,1,true), (0,0,1,true), (0,0,0,true), (0,0,0,false), (0,0,5,false), (0,0,4,false), (0,0,3,false), (0,0,3,false), (0,0,3,false), (0,0,0,false), (0,1,0,true), (0,0,0,false), (0,0,0,false), (0,0,0,true), (0,0,0,true), (0,0,3,false), (0,0,2,false), (0,0,0,false), (0,0,4,false), (0,0,3,false), (0,0,2,false), (0,0,2,false), (0,0,2,false), (0,0,0,false), (0,1,6,false), (0,0,0,false), (0,0,0,false), (0,0,4,false), (0,0,3,false), (0,0,2,false), (0,0,1,false), (0,0,0,false), (0,0,3,false), (0,0,2,false), (0,0,1,false), (0,0,1,false), (0,0,1,false), (0,0,0,false), (0,1,3,false), (0,0,0,false), (0,0,0,false)]
private def sample (p l : V) : Test := certificates[13*p.val+l.val]!
theorem excluded : ∀ p l : V, incident p l = false →
    pbit (sample p l) p = true ∧ lbit (sample p l) l = true := by decide +kernel

def selected (s : Selector) (p l : V) := if s.1 then s.2.1 = l else s.2.1 = p
instance (s : Selector) (p l : V) : Decidable (selected s p l) := by unfold selected; split <;> infer_instance

private theorem noSquare : ∀ a b : V, a ≠ b → ∀ c d : V, incident a c = true →
    incident b c = true → incident a d = true → incident b d = true → c = d := by decide +kernel
private theorem star (P Q : Finset V) (ok : ∀ a ∈ P, ∀ b ∈ Q, incident a b = true) :
    P.card ≤ 1 ∨ Q.card ≤ 1 := by
  by_cases h : P.card ≤ 1
  · exact Or.inl h
  · right
    rw [Finset.card_le_one_iff]
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge h)
    intro x y hx hy
    exact noSquare a b ab x y (ok a ha x hx) (ok b hb x hx) (ok a ha y hy) (ok b hb y hy)

private def omitted (side : Bool) (v : V) := edges.filter
    (fun e => if side then v = e.2 else v = e.1)
private theorem four : ∀ side v, (omitted side v).card = 4 := by decide +kernel
private theorem diag : ∀ v : V, incident v v = true := by decide +kernel
private theorem fiftyTwo : edges.card = 52 := by decide +kernel

theorem rectangleFloor (sel : Fin 9 → Selector) (k : Nat) (P Q : Fin k → Finset V)
    (nz : ∀ i, (P i).Nonempty ∧ (Q i).Nonempty)
    (sound : ∀ i t, ∀ a ∈ P i, ∀ b ∈ Q i, ¬(pbit t a = true ∧ lbit t b = true))
    (cover : ∀ a b, incident a b = true → (¬∃ j, selected (sel j) a b) →
      ∃ i, a ∈ P i ∧ b ∈ Q i) :
    19 ≤ (k-1) + ∑ i, (((P i).card-1) + ((Q i).card-1) + 1) := by
  classical
  let init (j : Fin 9) := omitted (sel j).1 (sel j).2.1
  let rect (i : Fin k) := (P i) ×ˢ (Q i)
  have ok i a (ha : a ∈ P i) b (hb : b ∈ Q i) : incident a b = true := by
    cases h : incident a b with
    | true => rfl
    | false => exact False.elim (sound i (sample a b) a ha b hb (excluded a b h))
  have initBound : (Finset.univ.biUnion init).card ≤ 36 := by
    have h := (Finset.card_biUnion_le (s := Finset.univ) (t := init)).trans
      (Finset.sum_le_sum (fun (j : Fin 9) _ => (four (sel j).1 (sel j).2.1).le))
    simpa using h
  have all : edges ⊆ Finset.univ.biUnion init ∪ Finset.univ.biUnion rect := by
    rintro ⟨a,b⟩ he
    by_cases hx : ∃ j, selected (sel j) a b
    · obtain ⟨j,hj⟩ := hx
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨he,hj⟩⟩)
    · obtain ⟨i,ha,hb⟩ := cover a b (Finset.mem_filter.mp he).2 hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_product.mpr ⟨ha,hb⟩⟩)
  have ec := (Finset.card_le_card all).trans (Finset.card_union_le _ _)
  rw [fiftyTwo] at ec
  have rectSum := Finset.card_biUnion_le (s := Finset.univ) (t := rect)
  have sixteen : 16 ≤ ∑ i, (rect i).card := by omega
  let centers := Finset.univ.image (fun i => (sel i).2.1)
  let hit (i : Fin k) := P i ∩ Q i
  have one (i : Fin k) : (hit i).card ≤ 1 := by
    rcases star (P i) (Q i) (ok i) with h | h
    · exact (Finset.card_le_card Finset.inter_subset_left).trans h
    · exact (Finset.card_le_card Finset.inter_subset_right).trans h
  have total : (Finset.univ : Finset V) ⊆ centers ∪ Finset.univ.biUnion hit := by
    intro v _
    by_cases hx : ∃ j, selected (sel j) v v
    · obtain ⟨j,hj⟩ := hx
      have e : (sel j).2.1 = v := by simpa [selected] using hj
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩)
    · obtain ⟨i,ha,hb⟩ := cover v v (diag v) hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨ha,hb⟩⟩)
  have diagCount := (Finset.card_le_card total).trans (Finset.card_union_le _ _)
  have hitBound := (Finset.card_biUnion_le (s := Finset.univ) (t := hit)).trans
    (Finset.sum_le_sum (fun i _ => one i))
  have nine : centers.card ≤ 9 := by
    simpa [centers] using (Finset.card_image_le :
      (Finset.univ.image (fun i => (sel i).2.1)).card ≤ (Finset.univ : Finset (Fin 9)).card)
  simp at hitBound diagCount
  have minCount : 4 ≤ k := by omega
  have cost (i : Fin k) : (rect i).card = ((P i).card-1) + ((Q i).card-1) + 1 := by
    have hp := Finset.card_pos.mpr (nz i).1
    have hq := Finset.card_pos.mpr (nz i).2
    rw [show (rect i).card = (P i).card * (Q i).card from Finset.card_product _ _]
    rcases star _ _ (ok i) with a | b
    · rw [show (P i).card = 1 by omega,one_mul]; omega
    · rw [show (Q i).card = 1 by omega,mul_one]; omega
  simp_rw [cost] at sixteen
  omega

def aux (s : Selector) (j : Fin 3) : Finset V :=
  let d := directions.getD s.2.2.val 1
  let shift (b : V) := if s.1 then s.2.1+b else s.2.1-b
  let a : Finset V := {shift 0,shift d}
  let b : Finset V := {shift (3*d),shift (9*d)}
  if j = 0 then a else if j = 1 then b else a ∪ b

theorem freePencilUnique : ∀ (s : Selector) (j : Fin 3) (v : V),
    (∀ b ∈ aux s j, (if s.1 then incident b v else incident v b) = true) → v = s.2.1 := by
  set_option maxHeartbeats 6000000 in decide +kernel

end PEqualNP.Outside.L_meta_19022_aux.Bounds

theorem PEqualNP.Outside.L_meta_19022 : (have x1 : List (Fin (13 : ℕ)) := [(1 : Fin (13 : ℕ)), (3 : Fin (13 : ℕ)), (9 : Fin (13 : ℕ))]; ∃ (x2 : Fin (9 : ℕ) → Bool × Fin (13 : ℕ) × Fin (3 : ℕ)) (x3 : PEqualNP.CircuitLowerBounds.Circuit),   PEqualNP.MetaComplexity.Monotone2 x3 ∧     x3.size ≤ (18 : ℕ) ∧       have x4 : (Fin (13 : ℕ) → Bool) → (Fin (13 : ℕ) → Bool) → Fin (53 : ℕ) → Bool := fun (x4 x5 : Fin (13 : ℕ) → Bool) (x6 : Fin (53 : ℕ)) =>         if ↑x6 < (13 : ℕ) then x4 (Fin.ofNat (13 : ℕ) ↑x6)         else           if ↑x6 < (26 : ℕ) then x5 (Fin.ofNat (13 : ℕ) (↑x6 - (13 : ℕ)))           else             have x7 : ℕ := ↑x6 - (26 : ℕ);             have x8 : Bool × Fin (13 : ℕ) × Fin (3 : ℕ) := x2 (Fin.ofNat (9 : ℕ) (x7 / (3 : ℕ)));             have x9 : Fin (13 : ℕ) := x1.getD ↑x8.2.2 (1 : Fin (13 : ℕ));             have x10 : Fin (13 : ℕ) → Bool := fun (x10 : Fin (13 : ℕ)) => if x8.1 = Bool.true then x4 (x8.2.1 + x10) else x5 (x8.2.1 - x10);             have x11 : Bool := x10 (0 : Fin (13 : ℕ)) || x10 x9;             have x12 : Bool := x10 ((3 : Fin (13 : ℕ)) * x9) || x10 ((9 : Fin (13 : ℕ)) * x9);             if x7 % (3 : ℕ) = (0 : ℕ) then x11 else if x7 % (3 : ℕ) = (1 : ℕ) then x12 else x11 || x12;       (∀ (x5 x6 : Fin (13 : ℕ)), x5 ∈ PEqualNP.HeptadCover.singerLines3 x6 → (¬∃ (x8 : Fin (9 : ℕ)), if (x2 x8).1 = Bool.true then (x2 x8).2.1 = x6 else (x2 x8).2.1 = x5) → PEqualNP.MetaComplexity.circuitFun (53 : ℕ) x3 (x4 (fun (x9 : Fin (13 : ℕ)) => x9 == x5) fun (x9 : Fin (13 : ℕ)) => x9 == x6) = Bool.true) ∧ ∀ x5 ∈ [(7405575 : ℕ), (23330829 : ℕ), (5799955 : ℕ), (22282261 : ℕ), (21757977 : ℕ), (19988517 : ℕ), (19415081 : ℕ), (6619269 : ℕ)], ∀ x7 ∈ x1, ∀ (x9 : Fin (13 : ℕ)) (x10 : Bool), PEqualNP.MetaComplexity.circuitFun (53 : ℕ) x3 (x4 (fun (x11 : Fin (13 : ℕ)) => x5.testBit (if x10 = Bool.true then (13 : ℕ) + ↑(-(x7 * x11 + x9)) else ↑(x7 * x11 + x9))) fun (x11 : Fin (13 : ℕ)) => x5.testBit (if x10 = Bool.true then ↑(-(x7 * x11 + x9)) else (13 : ℕ) + ↑(x7 * x11 + x9))) = Bool.false) := by
  sorry
