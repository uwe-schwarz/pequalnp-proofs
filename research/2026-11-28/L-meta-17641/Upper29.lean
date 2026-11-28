import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_17641_29

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

open PEqualNP.CircuitLowerBounds in
def W : Circuit := ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [27, 3]⟩, ⟨GateOp.or, [28, 9]⟩, ⟨GateOp.and, [29, 13]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [31, 5]⟩, ⟨GateOp.or, [32, 11]⟩, ⟨GateOp.and, [33, 15]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [35, 8]⟩, ⟨GateOp.or, [36, 1]⟩, ⟨GateOp.and, [37, 18]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [39, 9]⟩, ⟨GateOp.or, [40, 2]⟩, ⟨GateOp.and, [41, 19]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [43, 1]⟩, ⟨GateOp.or, [44, 7]⟩, ⟨GateOp.and, [45, 24]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.or, [47, 2]⟩, ⟨GateOp.or, [48, 8]⟩, ⟨GateOp.and, [49, 25]⟩, ⟨GateOp.or, [30, 34]⟩, ⟨GateOp.or, [51, 38]⟩, ⟨GateOp.or, [52, 42]⟩, ⟨GateOp.or, [53, 46]⟩, ⟨GateOp.or, [54, 50]⟩], 55⟩
def A (a b : Bool) : Bool := [a, b].all id
def O (a b : Bool) : Bool := [a, b].any id
theorem A_eq (a b : Bool) : A a b = (a && b) := by cases a <;> cases b <;> rfl
theorem O_eq (a b : Bool) : O a b = (a || b) := by cases a <;> cases b <;> rfl
theorem ev (x : Fin 26 → Bool) (h : Bool) : W.eval (List.ofFn x ++ [h]) = (O (O (O (O (O (A (O (O (O (x 0) (x 1)) (x 3)) (x 9)) (x 13)) (A (O (O (O (x 2) (x 3)) (x 5)) (x 11)) (x 15))) (A (O (O (O (x 5) (x 6)) (x 8)) (x 1)) (x 18))) (A (O (O (O (x 6) (x 7)) (x 9)) (x 2)) (x 19))) (A (O (O (O (x 11) (x 12)) (x 1)) (x 7)) (x 24))) (A (O (O (O (x 12) (x 0)) (x 2)) (x 8)) (x 25))) := by
  have hl : List.ofFn x = [x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 14, x 15, x 16, x 17, x 18, x 19, x 20, x 21, x 22, x 23, x 24, x 25] := by
    simp [List.ofFn_succ]
  rw [hl]
  simp only [W, Circuit.eval, Circuit.wires, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, GateOp.eval, List.any_cons, List.any_nil, List.all_cons, List.all_nil, id, Bool.or_false, Bool.and_true, A_eq, O_eq]

theorem aux : True := trivial

end PEqualNP.Outside.L_meta_17641_29

theorem PEqualNP.Outside.L_meta_17641_29 : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit), x1.size ≤ (29 : ℕ) ∧ (27 : ℕ) ≤ x1.output ∧ x1.output < (27 : ℕ) + x1.size ∧ PEqualNP.TopForm.IsAO2 (27 : ℕ) x1 ∧ (∀ x2 ∈ x1.gates, x2.inputs.Nodup) ∧ ∀ (x2 : Fin (26 : ℕ) → Bool), x1.eval (List.ofFn x2 ++ [x2 (1 : Fin (26 : ℕ)) || x2 (2 : Fin (26 : ℕ))]) = Bool.true ↔ ∃ (x3 : Fin (13 : ℕ)), ∃ x4 ∈ [(0 : Fin (13 : ℕ)), (2 : Fin (13 : ℕ)), (5 : Fin (13 : ℕ)), (6 : Fin (13 : ℕ)), (11 : Fin (13 : ℕ)), (12 : Fin (13 : ℕ))], (x3 = x4 ∨ x3 = x4 + (1 : Fin (13 : ℕ)) ∨ x3 = x4 + (3 : Fin (13 : ℕ)) ∨ x3 = x4 + (9 : Fin (13 : ℕ))) ∧ x2 (Fin.castAdd (13 : ℕ) x3) = Bool.true ∧ x2 (Fin.natAdd (13 : ℕ) x4) = Bool.true) := by
  refine ⟨L_meta_17641_29.W, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro x
    rw [L_meta_17641_29.ev]
    simp only [L_meta_17641_29.A_eq, L_meta_17641_29.O_eq, Bool.or_eq_true, Bool.and_eq_true]
    constructor
    · intro h
      rcases h with (((((⟨(((h | h) | h) | h), hl⟩ | ⟨(((h | h) | h) | h), hl⟩) | ⟨(((h | h) | h) | h), hl⟩) | ⟨(((h | h) | h) | h), hl⟩) | ⟨(((h | h) | h) | h), hl⟩) | ⟨(((h | h) | h) | h), hl⟩)
      · exact ⟨0, 0, by decide, by decide, h, hl⟩
      · exact ⟨1, 0, by decide, by decide, h, hl⟩
      · exact ⟨3, 0, by decide, by decide, h, hl⟩
      · exact ⟨9, 0, by decide, by decide, h, hl⟩
      · exact ⟨2, 2, by decide, by decide, h, hl⟩
      · exact ⟨3, 2, by decide, by decide, h, hl⟩
      · exact ⟨5, 2, by decide, by decide, h, hl⟩
      · exact ⟨11, 2, by decide, by decide, h, hl⟩
      · exact ⟨5, 5, by decide, by decide, h, hl⟩
      · exact ⟨6, 5, by decide, by decide, h, hl⟩
      · exact ⟨8, 5, by decide, by decide, h, hl⟩
      · exact ⟨1, 5, by decide, by decide, h, hl⟩
      · exact ⟨6, 6, by decide, by decide, h, hl⟩
      · exact ⟨7, 6, by decide, by decide, h, hl⟩
      · exact ⟨9, 6, by decide, by decide, h, hl⟩
      · exact ⟨2, 6, by decide, by decide, h, hl⟩
      · exact ⟨11, 11, by decide, by decide, h, hl⟩
      · exact ⟨12, 11, by decide, by decide, h, hl⟩
      · exact ⟨1, 11, by decide, by decide, h, hl⟩
      · exact ⟨7, 11, by decide, by decide, h, hl⟩
      · exact ⟨12, 12, by decide, by decide, h, hl⟩
      · exact ⟨0, 12, by decide, by decide, h, hl⟩
      · exact ⟨2, 12, by decide, by decide, h, hl⟩
      · exact ⟨8, 12, by decide, by decide, h, hl⟩
    · rintro ⟨x3, x4, hx4, hc, h1, h2⟩
      have key : ∀ x3 x4 : Fin 13, x4 ∈ ([0, 2, 5, 6, 11, 12] : List (Fin 13)) → (x3 = x4 ∨ x3 = x4 + 1 ∨ x3 = x4 + 3 ∨ x3 = x4 + 9) →
          (x3, x4) ∈ ([(0, 0), (1, 0), (3, 0), (9, 0), (2, 2), (3, 2), (5, 2), (11, 2), (5, 5), (6, 5), (8, 5), (1, 5), (6, 6), (7, 6), (9, 6), (2, 6), (11, 11), (12, 11), (1, 11), (7, 11), (12, 12), (0, 12), (2, 12), (8, 12)] : List (Fin 13 × Fin 13)) := by decide
      have hm := key x3 x4 hx4 hc
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨Or.inl (Or.inl (Or.inl h1)), h2⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨Or.inl (Or.inl (Or.inr h1)), h2⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨Or.inl (Or.inr h1), h2⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨Or.inr h1, h2⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl (Or.inl (Or.inl h1)), h2⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl (Or.inl (Or.inr h1)), h2⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl (Or.inr h1), h2⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inr h1, h2⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl (Or.inl (Or.inl h1)), h2⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl (Or.inl (Or.inr h1)), h2⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl (Or.inr h1), h2⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inr h1, h2⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨Or.inl (Or.inl (Or.inl h1)), h2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨Or.inl (Or.inl (Or.inr h1)), h2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨Or.inl (Or.inr h1), h2⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨Or.inr h1, h2⟩))
      · exact Or.inl (Or.inr ⟨Or.inl (Or.inl (Or.inl h1)), h2⟩)
      · exact Or.inl (Or.inr ⟨Or.inl (Or.inl (Or.inr h1)), h2⟩)
      · exact Or.inl (Or.inr ⟨Or.inl (Or.inr h1), h2⟩)
      · exact Or.inl (Or.inr ⟨Or.inr h1, h2⟩)
      · exact Or.inr ⟨Or.inl (Or.inl (Or.inl h1)), h2⟩
      · exact Or.inr ⟨Or.inl (Or.inl (Or.inr h1)), h2⟩
      · exact Or.inr ⟨Or.inl (Or.inr h1), h2⟩
      · exact Or.inr ⟨Or.inr h1, h2⟩
