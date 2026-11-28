import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18615

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.LowMerge
open PEqualNP.HeptadCover PEqualNP.GenericRejection

private def BitsLE (xs ys : List Bool) : Prop :=
  ∀ i, xs.getD i false = true → ys.getD i false = true

private lemma append_mono {xs ys as bs : List Bool}
    (hlen : xs.length = ys.length) (hxy : BitsLE xs ys) (hab : BitsLE as bs) :
    BitsLE (xs ++ as) (ys ++ bs) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getD_append _ _ _ _ h] at hi
    rw [List.getD_append _ _ _ _ (hlen ▸ h)]
    exact hxy i hi
  · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
    rw [List.getD_append_right _ _ _ _ (by omega), ← hlen]
    exact hab _ hi

private lemma gate_mono {g : Gate} (hop : g.op = GateOp.and ∨ g.op = GateOp.or)
    {xs ys : List Bool} (hxy : BitsLE xs ys) :
    g.op.eval (g.inputs.map fun i => xs.getD i false) = true →
      g.op.eval (g.inputs.map fun i => ys.getD i false) = true := by
  rcases hop with hop | hop
  · rw [hop]
    simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]
    rintro h _ ⟨i, hi, rfl⟩
    exact hxy i (h _ ⟨i, hi, rfl⟩)
  · rw [hop]
    simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]
    rintro ⟨_, ⟨i, hi, rfl⟩, h⟩
    exact ⟨_, ⟨i, hi, rfl⟩, hxy i h⟩

private def step (xs : List Bool) (g : Gate) : List Bool :=
  xs ++ [g.op.eval (g.inputs.map fun i => xs.getD i false)]

private lemma fold_mono (gs : List Gate)
    (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (xs ys : List Bool) (hlen : xs.length = ys.length) (hxy : BitsLE xs ys) :
    BitsLE (gs.foldl step xs) (gs.foldl step ys) := by
  induction gs generalizing xs ys with
  | nil => exact hxy
  | cons g gs ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    · simp [step, hlen]
    · apply append_mono hlen hxy
      intro i hi
      cases i with
      | zero => exact gate_mono (hgs g List.mem_cons_self) hxy hi
      | succ i => simp at hi

private lemma wire_true_mono {C : Circuit} (hC : Monotone2 C) {xs ys : List Bool}
    (hlen : xs.length = ys.length) (hxy : BitsLE xs ys) (i : ℕ) :
    wireVal C xs i = true → wireVal C ys i = true := by
  apply fold_mono C.gates _ xs ys hlen hxy i
  intro g hg
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hC g hg).1

private lemma ofFn_mono {n : ℕ} {f g : Fin n → Bool}
    (hfg : ∀ i, f i = true → g i = true) : BitsLE (List.ofFn f) (List.ofFn g) := by
  intro i hi
  by_cases h : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn] at hi
    rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
    exact hfg ⟨i, h⟩ hi
  · have h' : (List.ofFn f).length ≤ i := by simpa using Nat.le_of_not_gt h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h'] at hi
    cases hi

private lemma wire_incidence_mono {C : Circuit} (hC : Monotone2 C)
    {n m : ℕ} {X X' : Finset (Fin n)} {Y Y' : Finset (Fin m)}
    (hX : X ⊆ X') (hY : Y ⊆ Y') (i : ℕ) :
    wireVal C (incidenceInput X Y) i = true →
      wireVal C (incidenceInput X' Y') i = true := by
  apply wire_true_mono hC _ _ i
  · simp [incidenceInput]
  · unfold incidenceInput
    apply append_mono (by simp)
    · exact ofFn_mono (fun p hp => decide_eq_true (hX (of_decide_eq_true hp)))
    · exact ofFn_mono (fun l hl => decide_eq_true (hY (of_decide_eq_true hl)))


abbrev Axis := Sum (Fin 13) (Fin 13)
abbrev Cell := Fin 13 × Fin 13

def bareValue (C : Circuit) (w : ℕ) : Axis → Bool
  | .inl p => wireVal C (incidenceInput ({p} : Finset (Fin 13)) (∅ : Finset (Fin 13))) w
  | .inr l => wireVal C (incidenceInput (∅ : Finset (Fin 13)) ({l} : Finset (Fin 13))) w

def touches (i : Axis) (e : Cell) : Bool :=
  match i with
  | .inl p => decide (p = e.1)
  | .inr l => decide (l = e.2)

def offStar (i : Axis) : Finset Cell :=
  Finset.univ.filter fun e => e.1 ∉ singerLines3 e.2 ∧ touches i e = true

def onStar (i : Axis) : Finset Cell :=
  Finset.univ.filter fun e => e.1 ∈ singerLines3 e.2 ∧ touches i e = true

def leaks (C : Circuit) (w : ℕ) : Finset Cell :=
  Finset.univ.filter fun e => e.1 ∉ singerLines3 e.2 ∧ wireVal C (incidenceInput {e.1} {e.2}) w = true

lemma off_size : ∀ i, (offStar i).card = 9 := by decide +kernel
lemma on_size : ∀ i, (onStar i).card = 4 := by decide +kernel

lemma off_meet (i j : Axis) (hne : i ≠ j) : ((offStar i) ∩ (offStar j)).card ≤ 1 := by
  cases i with
  | inl p =>
    cases j with
    | inl q =>
      have empty : offStar (.inl p) ∩ offStar (.inl q) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        simp [offStar, touches] at he
        exact hne (congrArg Sum.inl (he.1.2.trans he.2.2.symm))
      simp [empty]
    | inr l =>
      have sub : offStar (.inl p) ∩ offStar (.inr l) ⊆ {(p,l)} := by
        intro e he
        obtain ⟨x,y⟩ := e
        simpa [offStar, touches, eq_comm, and_assoc] using (show x = p ∧ y = l from by
          simp [offStar,touches] at he
          exact ⟨he.1.2.symm, he.2.2.symm⟩)
      simpa using Finset.card_le_card sub
  | inr l =>
    cases j with
    | inr k =>
      have empty : offStar (.inr l) ∩ offStar (.inr k) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        simp [offStar, touches] at he
        exact hne (congrArg Sum.inr (he.1.2.trans he.2.2.symm))
      simp [empty]
    | inl p =>
      have sub : offStar (.inr l) ∩ offStar (.inl p) ⊆ {(p,l)} := by
        rintro ⟨x,y⟩ he
        simp [offStar,touches] at he
        simp [he.1.2, he.2.2]
      simpa using Finset.card_le_card sub

lemma star_leaks {C : Circuit} (hm : Monotone2 C) {w : ℕ} {i : Axis}
    (h : bareValue C w i = true) : offStar i ⊆ leaks C w := by
  rintro ⟨p,l⟩ he
  obtain ⟨hoff, ht⟩ := (Finset.mem_filter.mp he).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hoff, ?_⟩
  cases i with
  | inl q =>
    have heq : q = p := of_decide_eq_true ht
    subst q
    exact wire_incidence_mono hm (by rfl) (Finset.empty_subset _) w h
  | inr k =>
    have heq : k = l := of_decide_eq_true ht
    subst k
    exact wire_incidence_mono hm (Finset.empty_subset _) (by rfl) w h

theorem unique_bare {C : Circuit} (hm : Monotone2 C) {w : ℕ}
    (hs : (leaks C w).card ≤ 12) {i j : Axis}
    (hi : bareValue C w i = true) (hj : bareValue C w j = true) : i = j := by
  by_contra hne
  have h := Finset.card_le_card (Finset.union_subset (star_leaks hm hi) (star_leaks hm hj))
  have hu := Finset.card_union_add_card_inter (offStar i) (offStar j)
  have hmij := off_meet i j hne
  rw [off_size, off_size] at hu
  omega

theorem sparse_minimal_pairs {C : Circuit} (hm : Monotone2 C) {w : ℕ}
    (hs : (leaks C w).card ≤ 12) (hr : RightOnIncidentPairs singerLines3 ⟨C.gates,w⟩) :
    ∃ B : Finset Cell, B.card ≤ 4 ∧ ∀ (p l : Fin 13), p ∈ singerLines3 l → (p,l) ∉ B →
      bareValue C w (.inl p) = false ∧ bareValue C w (.inr l) = false ∧
      wireVal C (incidenceInput {p} {l}) w = true := by
  classical
  by_cases existsOn : ∃ i, bareValue C w i = true
  · obtain ⟨i, hi⟩ := existsOn
    refine ⟨onStar i, (on_size i).le, ?_⟩
    intro p l hpl hout
    have hleft : bareValue C w (.inl p) = false := by
      cases h : bareValue C w (.inl p) <;> try rfl
      have e := unique_bare hm hs hi h
      subst i
      exact False.elim (hout (by simp [onStar, touches, hpl]))
    have hright : bareValue C w (.inr l) = false := by
      cases h : bareValue C w (.inr l) <;> try rfl
      have e := unique_bare hm hs hi h
      subst i
      exact False.elim (hout (by simp [onStar, touches, hpl]))
    exact ⟨hleft, hright, hr l p hpl⟩
  · refine ⟨∅, by simp, ?_⟩
    intro p l hpl _
    have zero (i : Axis) : bareValue C w i = false := by
      cases h : bareValue C w i <;> try rfl
      exact False.elim (existsOn ⟨i,h⟩)
    exact ⟨zero _, zero _, hr l p hpl⟩


def incidentCells : Finset Cell := Finset.univ.filter fun e => e.1 ∈ singerLines3 e.2

lemma incident_count : incidentCells.card = 52 := by decide +kernel

theorem forty_eight {C : Circuit} (hm : Monotone2 C) {w : ℕ}
    (hs : (leaks C w).card ≤ 12) (hr : RightOnIncidentPairs singerLines3 ⟨C.gates,w⟩) :
    ∃ T : Finset Cell, 48 ≤ T.card ∧ ∀ e ∈ T, e.1 ∈ singerLines3 e.2 ∧
      bareValue C w (.inl e.1) = false ∧ bareValue C w (.inr e.2) = false ∧
      wireVal C (incidenceInput {e.1} {e.2}) w = true := by
  obtain ⟨B, hb, hh⟩ := sparse_minimal_pairs hm hs hr
  refine ⟨incidentCells \ B, ?_, ?_⟩
  · have h := Finset.le_card_sdiff B incidentCells
    rw [incident_count] at h
    omega
  · intro e he
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp he
    have hinc := (Finset.mem_filter.mp hin).2
    exact ⟨hinc, hh _ _ hinc hout⟩

end PEqualNP.Outside.L_meta_18615

theorem PEqualNP.Outside.L_meta_18615 : (∀ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 x3 : ℕ),   PEqualNP.MetaComplexity.Monotone2 x1 →     PEqualNP.MetaComplexity.NestedCover.ReadsBack (26 : ℕ) x1 →       x2 < (26 : ℕ) + x1.size →         x3 < (26 : ℕ) + x1.size →           x3 < x2 →             have x9 : ℕ → Finset (Fin (13 : ℕ)) → Bool := fun (x9 : ℕ) (x10 : Finset (Fin (13 : ℕ))) => PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput x10 (PEqualNP.HeptadCover.missLines PEqualNP.HeptadCover.singerLines3 x10)) x9;             have x10 : ℕ → Finset (Fin (13 : ℕ) × Fin (13 : ℕ)) := fun (x10 : ℕ) => {x11 : Fin (13 : ℕ) × Fin (13 : ℕ) | x11.1 ∉ PEqualNP.HeptadCover.singerLines3 x11.2 ∧ PEqualNP.LowMerge.wireVal x1 (PEqualNP.GenericRejection.incidenceInput {x11.1} {x11.2}) x10 = Bool.true};             (x10 x2).card ≤ (12 : ℕ) → PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x2 : PEqualNP.CircuitLowerBounds.Circuit } → PEqualNP.GenericRejection.RightOnIncidentPairs PEqualNP.HeptadCover.singerLines3 { gates := x1.gates, output := x3 : PEqualNP.CircuitLowerBounds.Circuit } → (∀ (x14 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x14 → x9 x2 x14 = Bool.false ∨ x9 x3 x14 = Bool.false) → (∃ (x15 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x15 ∧ x9 x2 x15 = Bool.false ∧ x9 x3 x15 = Bool.true) → (∃ (x16 : Finset (Fin (13 : ℕ))), PEqualNP.HeptadCover.IsQuadrangle PEqualNP.HeptadCover.singerLines3 x16 ∧ x9 x3 x16 = Bool.false ∧ x9 x2 x16 = Bool.true) → (63 : ℕ) ≤ x1.size) := by
  intro C a b hm hr ha hb hba V E hle hgood hother hs h1 h2
  obtain ⟨T, hT, hminimal⟩ := PEqualNP.Outside.L_meta_18615.forty_eight hm (w := a) hle hgood
  sorry
