import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9248
open PEqualNP.ProofComplexity PEqualNP.Search
abbrev V := Fin 4 × Fin 3
def run0 : List (Clause V) := []
def c0 : Clause V := ({((1, 1), false), ((2, 0), true)} : Clause V)
def run1 := c0 :: run0
def G0 := PHP 4 3 ∪ {D | D ∈ run0}
def A0 := negLit '' (↑c0 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step0 : IsRUP G0 c0 := by
  show ∃ D ∈ G0, ∀ l ∈ D, UPForces G0 A0 (negLit l)
  have p5 : UPForces G0 A0 ((1, 1), true) := UPForces.hyp ⟨((1, 1), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n7 : UPForces G0 A0 ((2, 0), false) := UPForces.hyp ⟨((2, 0), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n2 : UPForces G0 A0 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p5
  have n8 : UPForces G0 A0 ((2, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5
    · exact (hne rfl).elim
  have n11 : UPForces G0 A0 ((3, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5
    · exact (hne rfl).elim
  have p9 : UPForces G0 A0 ((2, 2), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n7
    · exact n8
    · exact (hne rfl).elim
  have n3 : UPForces G0 A0 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((2, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p9
  have n12 : UPForces G0 A0 ((3, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p9
    · exact (hne rfl).elim
  have p1 : UPForces G0 A0 ((0, 0), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n2
    · exact n3
  have p10 : UPForces G0 A0 ((3, 0), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n11
    · exact n12
  refine ⟨({((0, 0), false), ((3, 0), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,0,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p1
  · exact p10
theorem proof1 : IsRUPRun (PHP 4 3) run1 := IsRUPRun.learn IsRUPRun.nil step0

def c1 : Clause V := ({((3, 0), false)} : Clause V)
def run2 := c1 :: run1
def G1 := PHP 4 3 ∪ {D | D ∈ run1}
def A1 := negLit '' (↑c1 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step1 : IsRUP G1 c1 := by
  show ∃ D ∈ G1, ∀ l ∈ D, UPForces G1 A1 (negLit l)
  have p10 : UPForces G1 A1 ((3, 0), true) := UPForces.hyp ⟨((3, 0), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n1 : UPForces G1 A1 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((3, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10
  have n4 : UPForces G1 A1 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((3, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10
  have n7 : UPForces G1 A1 ((2, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((3, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10
  have n5 : UPForces G1 A1 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 0), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 1), false), ((2, 0), true)} : Clause V) ∈ run1 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact n7
  have p6 : UPForces G1 A1 ((1, 2), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n4
    · exact n5
    · exact (hne rfl).elim
  have n3 : UPForces G1 A1 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((1, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p6
  have n9 : UPForces G1 A1 ((2, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((2, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6
    · exact (hne rfl).elim
  have p2 : UPForces G1 A1 ((0, 1), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n1
    · exact (hne rfl).elim
    · exact n3
  have p8 : UPForces G1 A1 ((2, 1), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n7
    · exact (hne rfl).elim
    · exact n9
  refine ⟨({((0, 1), false), ((2, 1), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,1,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p2
  · exact p8
theorem proof2 : IsRUPRun (PHP 4 3) run2 := IsRUPRun.learn proof1 step1

def c2 : Clause V := ({((0, 0), false)} : Clause V)
def run3 := c2 :: run2
def G2 := PHP 4 3 ∪ {D | D ∈ run2}
def A2 := negLit '' (↑c2 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step2 : IsRUP G2 c2 := by
  show ∃ D ∈ G2, ∀ l ∈ D, UPForces G2 A2 (negLit l)
  have p1 : UPForces G2 A2 ((0, 0), true) := UPForces.hyp ⟨((0, 0), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n4 : UPForces G2 A2 ((1, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((1, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1
    · exact (hne rfl).elim
  have n7 : UPForces G2 A2 ((2, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((2, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1
    · exact (hne rfl).elim
  have n10 : UPForces G2 A2 ((3, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((3, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1
    · exact (hne rfl).elim
  have n5 : UPForces G2 A2 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 0), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 1), false), ((2, 0), true)} : Clause V) ∈ run2 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact n7
  have p6 : UPForces G2 A2 ((1, 2), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n4
    · exact n5
    · exact (hne rfl).elim
  have n9 : UPForces G2 A2 ((2, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((2, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6
    · exact (hne rfl).elim
  have n12 : UPForces G2 A2 ((3, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6
    · exact (hne rfl).elim
  have p8 : UPForces G2 A2 ((2, 1), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n7
    · exact (hne rfl).elim
    · exact n9
  have p11 : UPForces G2 A2 ((3, 1), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n10
    · exact (hne rfl).elim
    · exact n12
  refine ⟨({((2, 1), false), ((3, 1), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,1,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p8
  · exact p11
theorem proof3 : IsRUPRun (PHP 4 3) run3 := IsRUPRun.learn proof2 step2

def c3 : Clause V := ({((3, 1), true)} : Clause V)
def run4 := c3 :: run3
def G3 := PHP 4 3 ∪ {D | D ∈ run3}
def A3 := negLit '' (↑c3 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step3 : IsRUP G3 c3 := by
  show ∃ D ∈ G3, ∀ l ∈ D, UPForces G3 A3 (negLit l)
  have n11 : UPForces G3 A3 ((3, 1), false) := UPForces.hyp ⟨((3, 1), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n10 : UPForces G3 A3 ((3, 0), false) := by
    refine UPForces.unit (D := ({((3, 0), false)} : Clause V)) (Set.mem_union_right _ (show ({((3, 0), false)} : Clause V) ∈ run3 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have n1 : UPForces G3 A3 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false)} : Clause V)) (Set.mem_union_right _ (show ({((0, 0), false)} : Clause V) ∈ run3 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have p12 : UPForces G3 A3 ((3, 2), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n10
    · exact n11
    · exact (hne rfl).elim
  have n3 : UPForces G3 A3 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p12
  have n6 : UPForces G3 A3 ((1, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p12
  have n9 : UPForces G3 A3 ((2, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p12
  have p2 : UPForces G3 A3 ((0, 1), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n1
    · exact (hne rfl).elim
    · exact n3
  have n5 : UPForces G3 A3 ((1, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2
    · exact (hne rfl).elim
  have n8 : UPForces G3 A3 ((2, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((2, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2
    · exact (hne rfl).elim
  have p4 : UPForces G3 A3 ((1, 0), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n5
    · exact n6
  have p7 : UPForces G3 A3 ((2, 0), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n8
    · exact n9
  refine ⟨({((1, 0), false), ((2, 0), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,0,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p4
  · exact p7
theorem proof4 : IsRUPRun (PHP 4 3) run4 := IsRUPRun.learn proof3 step3

def c4 : Clause V := (∅ : Clause V)
def run5 := c4 :: run4
def G4 := PHP 4 3 ∪ {D | D ∈ run4}
def A4 := negLit '' (↑c4 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step4 : IsRUP G4 c4 := by
  show ∃ D ∈ G4, ∀ l ∈ D, UPForces G4 A4 (negLit l)
  have n1 : UPForces G4 A4 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false)} : Clause V)) (Set.mem_union_right _ (show ({((0, 0), false)} : Clause V) ∈ run4 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have p11 : UPForces G4 A4 ((3, 1), true) := by
    refine UPForces.unit (D := ({((3, 1), true)} : Clause V)) (Set.mem_union_right _ (show ({((3, 1), true)} : Clause V) ∈ run4 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have n2 : UPForces G4 A4 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p11
  have n5 : UPForces G4 A4 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p11
  have n8 : UPForces G4 A4 ((2, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p11
  have p3 : UPForces G4 A4 ((0, 2), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n1
    · exact n2
    · exact (hne rfl).elim
  have n6 : UPForces G4 A4 ((1, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((1, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3
    · exact (hne rfl).elim
  have n9 : UPForces G4 A4 ((2, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((2, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3
    · exact (hne rfl).elim
  have p4 : UPForces G4 A4 ((1, 0), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n5
    · exact n6
  have p7 : UPForces G4 A4 ((2, 0), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n8
    · exact n9
  refine ⟨({((1, 0), false), ((2, 0), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,0,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p4
  · exact p7
theorem proof5 : IsRUPRun (PHP 4 3) run5 := IsRUPRun.learn proof4 step4

theorem upper : ∃ ρ : List (Clause V), IsRUPRun (PHP 4 3) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 5 :=
  ⟨run5,proof5,List.Mem.head _,by decide⟩
end PEqualNP.Outside.L_meta_9248
