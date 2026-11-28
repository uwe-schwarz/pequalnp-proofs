import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_9248
open PEqualNP.ProofComplexity PEqualNP.Search
abbrev V := Fin 5 × Fin 4
def run0 : List (Clause V) := []
def c0 : Clause V := ({((1, 1), false), ((2, 2), true), ((2, 3), true), ((4, 2), true)} : Clause V)
def run1 := c0 :: run0
def G0 := PHP 5 4 ∪ {D | D ∈ run0}
def A0 := negLit '' (↑c0 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step0 : IsRUP G0 c0 := by
  show ∃ D ∈ G0, ∀ l ∈ D, UPForces G0 A0 (negLit l)
  have p6 : UPForces G0 A0 ((1, 1), true) := UPForces.hyp ⟨((1, 1), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n11 : UPForces G0 A0 ((2, 2), false) := UPForces.hyp ⟨((2, 2), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n12 : UPForces G0 A0 ((2, 3), false) := UPForces.hyp ⟨((2, 3), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n19 : UPForces G0 A0 ((4, 2), false) := UPForces.hyp ⟨((4, 2), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n2 : UPForces G0 A0 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p6
  have n10 : UPForces G0 A0 ((2, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6
    · exact (hne rfl).elim
  have n14 : UPForces G0 A0 ((3, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6
    · exact (hne rfl).elim
  have n18 : UPForces G0 A0 ((4, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((4, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6
    · exact (hne rfl).elim
  have p9 : UPForces G0 A0 ((2, 0), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n10
    · exact n11
    · exact n12
  have n1 : UPForces G0 A0 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((2, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p9
  have n13 : UPForces G0 A0 ((3, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((3, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p9
    · exact (hne rfl).elim
  have n17 : UPForces G0 A0 ((4, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p9
    · exact (hne rfl).elim
  have p20 : UPForces G0 A0 ((4, 3), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact n18
    · exact n19
    · exact (hne rfl).elim
  have n4 : UPForces G0 A0 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20
  have n16 : UPForces G0 A0 ((3, 3), false) := by
    refine UPForces.unit (D := ({((3, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20
  have p3 : UPForces G0 A0 ((0, 2), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n1
    · exact n2
    · exact (hne rfl).elim
    · exact n4
  have p15 : UPForces G0 A0 ((3, 2), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n13
    · exact n14
    · exact (hne rfl).elim
    · exact n16
  refine ⟨({((0, 2), false), ((3, 2), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,2,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p3
  · exact p15
theorem proof1 : IsRUPRun (PHP 5 4) run1 := IsRUPRun.learn IsRUPRun.nil step0

def c1 : Clause V := ({((1, 0), true), ((1, 1), true), ((2, 2), false), ((4, 0), true)} : Clause V)
def run2 := c1 :: run1
def G1 := PHP 5 4 ∪ {D | D ∈ run1}
def A1 := negLit '' (↑c1 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step1 : IsRUP G1 c1 := by
  show ∃ D ∈ G1, ∀ l ∈ D, UPForces G1 A1 (negLit l)
  have n5 : UPForces G1 A1 ((1, 0), false) := UPForces.hyp ⟨((1, 0), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n6 : UPForces G1 A1 ((1, 1), false) := UPForces.hyp ⟨((1, 1), true), Finset.mem_coe.2 (by decide), rfl⟩
  have p11 : UPForces G1 A1 ((2, 2), true) := UPForces.hyp ⟨((2, 2), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n17 : UPForces G1 A1 ((4, 0), false) := UPForces.hyp ⟨((4, 0), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n3 : UPForces G1 A1 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((2, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p11
  have n7 : UPForces G1 A1 ((1, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((2, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p11
  have n15 : UPForces G1 A1 ((3, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p11
    · exact (hne rfl).elim
  have n19 : UPForces G1 A1 ((4, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p11
    · exact (hne rfl).elim
  have p8 : UPForces G1 A1 ((1, 3), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n5
    · exact n6
    · exact n7
    · exact (hne rfl).elim
  have n4 : UPForces G1 A1 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((1, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p8
  have n16 : UPForces G1 A1 ((3, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((3, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8
    · exact (hne rfl).elim
  have n20 : UPForces G1 A1 ((4, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8
    · exact (hne rfl).elim
  have p18 : UPForces G1 A1 ((4, 1), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact (hne rfl).elim
    · exact n19
    · exact n20
  have n2 : UPForces G1 A1 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((4, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18
  have n14 : UPForces G1 A1 ((3, 1), false) := by
    refine UPForces.unit (D := ({((3, 1), false), ((4, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p18
  have p1 : UPForces G1 A1 ((0, 0), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n2
    · exact n3
    · exact n4
  have p13 : UPForces G1 A1 ((3, 0), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n14
    · exact n15
    · exact n16
  refine ⟨({((0, 0), false), ((3, 0), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,0,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p1
  · exact p13
theorem proof2 : IsRUPRun (PHP 5 4) run2 := IsRUPRun.learn proof1 step1

def c2 : Clause V := ({((1, 0), false), ((2, 1), true), ((4, 1), true), ((4, 3), true)} : Clause V)
def run3 := c2 :: run2
def G2 := PHP 5 4 ∪ {D | D ∈ run2}
def A2 := negLit '' (↑c2 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step2 : IsRUP G2 c2 := by
  show ∃ D ∈ G2, ∀ l ∈ D, UPForces G2 A2 (negLit l)
  have p5 : UPForces G2 A2 ((1, 0), true) := UPForces.hyp ⟨((1, 0), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n10 : UPForces G2 A2 ((2, 1), false) := UPForces.hyp ⟨((2, 1), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n18 : UPForces G2 A2 ((4, 1), false) := UPForces.hyp ⟨((4, 1), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n20 : UPForces G2 A2 ((4, 3), false) := UPForces.hyp ⟨((4, 3), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n1 : UPForces G2 A2 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((1, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p5
  have n9 : UPForces G2 A2 ((2, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((2, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5
    · exact (hne rfl).elim
  have n13 : UPForces G2 A2 ((3, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((3, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5
    · exact (hne rfl).elim
  have n17 : UPForces G2 A2 ((4, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5
    · exact (hne rfl).elim
  have p19 : UPForces G2 A2 ((4, 2), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact n18
    · exact (hne rfl).elim
    · exact n20
  have n3 : UPForces G2 A2 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p19
  have n11 : UPForces G2 A2 ((2, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p19
  have n15 : UPForces G2 A2 ((3, 2), false) := by
    refine UPForces.unit (D := ({((3, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p19
  have p12 : UPForces G2 A2 ((2, 3), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n9
    · exact n10
    · exact n11
    · exact (hne rfl).elim
  have n4 : UPForces G2 A2 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((2, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p12
  have n16 : UPForces G2 A2 ((3, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((3, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p12
    · exact (hne rfl).elim
  have p2 : UPForces G2 A2 ((0, 1), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n1
    · exact (hne rfl).elim
    · exact n3
    · exact n4
  have p14 : UPForces G2 A2 ((3, 1), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n13
    · exact (hne rfl).elim
    · exact n15
    · exact n16
  refine ⟨({((0, 1), false), ((3, 1), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,1,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p2
  · exact p14
theorem proof3 : IsRUPRun (PHP 5 4) run3 := IsRUPRun.learn proof2 step2

def c3 : Clause V := ({((1, 2), false), ((2, 1), false), ((4, 0), true)} : Clause V)
def run4 := c3 :: run3
def G3 := PHP 5 4 ∪ {D | D ∈ run3}
def A3 := negLit '' (↑c3 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step3 : IsRUP G3 c3 := by
  show ∃ D ∈ G3, ∀ l ∈ D, UPForces G3 A3 (negLit l)
  have p7 : UPForces G3 A3 ((1, 2), true) := UPForces.hyp ⟨((1, 2), false), Finset.mem_coe.2 (by decide), rfl⟩
  have p10 : UPForces G3 A3 ((2, 1), true) := UPForces.hyp ⟨((2, 1), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n17 : UPForces G3 A3 ((4, 0), false) := UPForces.hyp ⟨((4, 0), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n2 : UPForces G3 A3 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((2, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10
  have n14 : UPForces G3 A3 ((3, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p10
    · exact (hne rfl).elim
  have n18 : UPForces G3 A3 ((4, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((4, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p10
    · exact (hne rfl).elim
  have n3 : UPForces G3 A3 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((1, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p7
  have n15 : UPForces G3 A3 ((3, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p7
    · exact (hne rfl).elim
  have n19 : UPForces G3 A3 ((4, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p7
    · exact (hne rfl).elim
  have p20 : UPForces G3 A3 ((4, 3), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact n18
    · exact n19
    · exact (hne rfl).elim
  have n4 : UPForces G3 A3 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20
  have n16 : UPForces G3 A3 ((3, 3), false) := by
    refine UPForces.unit (D := ({((3, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20
  have p1 : UPForces G3 A3 ((0, 0), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n2
    · exact n3
    · exact n4
  have p13 : UPForces G3 A3 ((3, 0), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n14
    · exact n15
    · exact n16
  refine ⟨({((0, 0), false), ((3, 0), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,0,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p1
  · exact p13
theorem proof4 : IsRUPRun (PHP 5 4) run4 := IsRUPRun.learn proof3 step3

def c4 : Clause V := ({((0, 1), false), ((1, 3), true), ((4, 3), true)} : Clause V)
def run5 := c4 :: run4
def G4 := PHP 5 4 ∪ {D | D ∈ run4}
def A4 := negLit '' (↑c4 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step4 : IsRUP G4 c4 := by
  show ∃ D ∈ G4, ∀ l ∈ D, UPForces G4 A4 (negLit l)
  have p2 : UPForces G4 A4 ((0, 1), true) := UPForces.hyp ⟨((0, 1), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n8 : UPForces G4 A4 ((1, 3), false) := UPForces.hyp ⟨((1, 3), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n20 : UPForces G4 A4 ((4, 3), false) := UPForces.hyp ⟨((4, 3), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n6 : UPForces G4 A4 ((1, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2
    · exact (hne rfl).elim
  have n10 : UPForces G4 A4 ((2, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((2, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2
    · exact (hne rfl).elim
  have n14 : UPForces G4 A4 ((3, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2
    · exact (hne rfl).elim
  have n18 : UPForces G4 A4 ((4, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((4, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2
    · exact (hne rfl).elim
  have n5 : UPForces G4 A4 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((2, 1), true), ((4, 1), true), ((4, 3), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 0), false), ((2, 1), true), ((4, 1), true), ((4, 3), true)} : Clause V) ∈ run4 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n10
    · exact n18
    · exact n20
  have p7 : UPForces G4 A4 ((1, 2), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n5
    · exact n6
    · exact (hne rfl).elim
    · exact n8
  have n11 : UPForces G4 A4 ((2, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((2, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p7
    · exact (hne rfl).elim
  have n15 : UPForces G4 A4 ((3, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p7
    · exact (hne rfl).elim
  have n19 : UPForces G4 A4 ((4, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p7
    · exact (hne rfl).elim
  have p17 : UPForces G4 A4 ((4, 0), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n18
    · exact n19
    · exact n20
  have n9 : UPForces G4 A4 ((2, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p17
  have n13 : UPForces G4 A4 ((3, 0), false) := by
    refine UPForces.unit (D := ({((3, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p17
  have p12 : UPForces G4 A4 ((2, 3), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n9
    · exact n10
    · exact n11
    · exact (hne rfl).elim
  have p16 : UPForces G4 A4 ((3, 3), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n13
    · exact n14
    · exact n15
    · exact (hne rfl).elim
  refine ⟨({((2, 3), false), ((3, 3), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,3,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p12
  · exact p16
theorem proof5 : IsRUPRun (PHP 5 4) run5 := IsRUPRun.learn proof4 step4

def c5 : Clause V := ({((0, 0), true), ((3, 3), false)} : Clause V)
def run6 := c5 :: run5
def G5 := PHP 5 4 ∪ {D | D ∈ run5}
def A5 := negLit '' (↑c5 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step5 : IsRUP G5 c5 := by
  show ∃ D ∈ G5, ∀ l ∈ D, UPForces G5 A5 (negLit l)
  have n1 : UPForces G5 A5 ((0, 0), false) := UPForces.hyp ⟨((0, 0), true), Finset.mem_coe.2 (by decide), rfl⟩
  have p16 : UPForces G5 A5 ((3, 3), true) := UPForces.hyp ⟨((3, 3), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n4 : UPForces G5 A5 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((3, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p16
  have n8 : UPForces G5 A5 ((1, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((3, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p16
  have n12 : UPForces G5 A5 ((2, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((3, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p16
  have n20 : UPForces G5 A5 ((4, 3), false) := by
    refine UPForces.unit (D := ({((3, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p16
    · exact (hne rfl).elim
  have n2 : UPForces G5 A5 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 3), true), ((4, 3), true)} : Clause V)) (Set.mem_union_right _ (show ({((0, 1), false), ((1, 3), true), ((4, 3), true)} : Clause V) ∈ run5 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n8
    · exact n20
  have p3 : UPForces G5 A5 ((0, 2), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n1
    · exact n2
    · exact (hne rfl).elim
    · exact n4
  have n7 : UPForces G5 A5 ((1, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((1, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3
    · exact (hne rfl).elim
  have n11 : UPForces G5 A5 ((2, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((2, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3
    · exact (hne rfl).elim
  have n19 : UPForces G5 A5 ((4, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3
    · exact (hne rfl).elim
  have n6 : UPForces G5 A5 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 2), true), ((2, 3), true), ((4, 2), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 1), false), ((2, 2), true), ((2, 3), true), ((4, 2), true)} : Clause V) ∈ run5 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n11
    · exact n12
    · exact n19
  have p5 : UPForces G5 A5 ((1, 0), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n6
    · exact n7
    · exact n8
  have n9 : UPForces G5 A5 ((2, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((2, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5
    · exact (hne rfl).elim
  have n17 : UPForces G5 A5 ((4, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5
    · exact (hne rfl).elim
  have p10 : UPForces G5 A5 ((2, 1), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n9
    · exact (hne rfl).elim
    · exact n11
    · exact n12
  have p18 : UPForces G5 A5 ((4, 1), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact (hne rfl).elim
    · exact n19
    · exact n20
  refine ⟨({((2, 1), false), ((4, 1), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,1,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p10
  · exact p18
theorem proof6 : IsRUPRun (PHP 5 4) run6 := IsRUPRun.learn proof5 step5

def c6 : Clause V := ({((2, 3), false), ((3, 0), false)} : Clause V)
def run7 := c6 :: run6
def G6 := PHP 5 4 ∪ {D | D ∈ run6}
def A6 := negLit '' (↑c6 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step6 : IsRUP G6 c6 := by
  show ∃ D ∈ G6, ∀ l ∈ D, UPForces G6 A6 (negLit l)
  have p12 : UPForces G6 A6 ((2, 3), true) := UPForces.hyp ⟨((2, 3), false), Finset.mem_coe.2 (by decide), rfl⟩
  have p13 : UPForces G6 A6 ((3, 0), true) := UPForces.hyp ⟨((3, 0), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n1 : UPForces G6 A6 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((3, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p13
  have n5 : UPForces G6 A6 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((3, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p13
  have n17 : UPForces G6 A6 ((4, 0), false) := by
    refine UPForces.unit (D := ({((3, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p13
    · exact (hne rfl).elim
  have n4 : UPForces G6 A6 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((2, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p12
  have n8 : UPForces G6 A6 ((1, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((2, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p12
  have n20 : UPForces G6 A6 ((4, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p12
    · exact (hne rfl).elim
  have n2 : UPForces G6 A6 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 3), true), ((4, 3), true)} : Clause V)) (Set.mem_union_right _ (show ({((0, 1), false), ((1, 3), true), ((4, 3), true)} : Clause V) ∈ run6 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n8
    · exact n20
  have p3 : UPForces G6 A6 ((0, 2), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n1
    · exact n2
    · exact (hne rfl).elim
    · exact n4
  have n7 : UPForces G6 A6 ((1, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((1, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3
    · exact (hne rfl).elim
  have n19 : UPForces G6 A6 ((4, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3
    · exact (hne rfl).elim
  have p6 : UPForces G6 A6 ((1, 1), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n5
    · exact (hne rfl).elim
    · exact n7
    · exact n8
  have p18 : UPForces G6 A6 ((4, 1), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact (hne rfl).elim
    · exact n19
    · exact n20
  refine ⟨({((1, 1), false), ((4, 1), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,1,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p6
  · exact p18
theorem proof7 : IsRUPRun (PHP 5 4) run7 := IsRUPRun.learn proof6 step6

def c7 : Clause V := ({((1, 3), true), ((3, 1), false), ((4, 3), true)} : Clause V)
def run8 := c7 :: run7
def G7 := PHP 5 4 ∪ {D | D ∈ run7}
def A7 := negLit '' (↑c7 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step7 : IsRUP G7 c7 := by
  show ∃ D ∈ G7, ∀ l ∈ D, UPForces G7 A7 (negLit l)
  have n8 : UPForces G7 A7 ((1, 3), false) := UPForces.hyp ⟨((1, 3), true), Finset.mem_coe.2 (by decide), rfl⟩
  have p14 : UPForces G7 A7 ((3, 1), true) := UPForces.hyp ⟨((3, 1), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n20 : UPForces G7 A7 ((4, 3), false) := UPForces.hyp ⟨((4, 3), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n2 : UPForces G7 A7 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p14
  have n6 : UPForces G7 A7 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p14
  have n10 : UPForces G7 A7 ((2, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p14
  have n18 : UPForces G7 A7 ((4, 1), false) := by
    refine UPForces.unit (D := ({((3, 1), false), ((4, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p14
    · exact (hne rfl).elim
  have n5 : UPForces G7 A7 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((2, 1), true), ((4, 1), true), ((4, 3), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 0), false), ((2, 1), true), ((4, 1), true), ((4, 3), true)} : Clause V) ∈ run7 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n10
    · exact n18
    · exact n20
  have p7 : UPForces G7 A7 ((1, 2), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n5
    · exact n6
    · exact (hne rfl).elim
    · exact n8
  have n3 : UPForces G7 A7 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((1, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p7
  have n11 : UPForces G7 A7 ((2, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((2, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p7
    · exact (hne rfl).elim
  have n19 : UPForces G7 A7 ((4, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p7
    · exact (hne rfl).elim
  have p17 : UPForces G7 A7 ((4, 0), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n18
    · exact n19
    · exact n20
  have n1 : UPForces G7 A7 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p17
  have n9 : UPForces G7 A7 ((2, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p17
  have p4 : UPForces G7 A7 ((0, 3), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n1
    · exact n2
    · exact n3
    · exact (hne rfl).elim
  have p12 : UPForces G7 A7 ((2, 3), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n9
    · exact n10
    · exact n11
    · exact (hne rfl).elim
  refine ⟨({((0, 3), false), ((2, 3), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,3,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p4
  · exact p12
theorem proof8 : IsRUPRun (PHP 5 4) run8 := IsRUPRun.learn proof7 step7

def c8 : Clause V := ({((1, 0), true), ((2, 2), false), ((4, 0), true)} : Clause V)
def run9 := c8 :: run8
def G8 := PHP 5 4 ∪ {D | D ∈ run8}
def A8 := negLit '' (↑c8 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step8 : IsRUP G8 c8 := by
  show ∃ D ∈ G8, ∀ l ∈ D, UPForces G8 A8 (negLit l)
  have n5 : UPForces G8 A8 ((1, 0), false) := UPForces.hyp ⟨((1, 0), true), Finset.mem_coe.2 (by decide), rfl⟩
  have p11 : UPForces G8 A8 ((2, 2), true) := UPForces.hyp ⟨((2, 2), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n17 : UPForces G8 A8 ((4, 0), false) := UPForces.hyp ⟨((4, 0), true), Finset.mem_coe.2 (by decide), rfl⟩
  have n3 : UPForces G8 A8 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((2, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p11
  have n15 : UPForces G8 A8 ((3, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p11
    · exact (hne rfl).elim
  have n19 : UPForces G8 A8 ((4, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p11
    · exact (hne rfl).elim
  have p6 : UPForces G8 A8 ((1, 1), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((2, 2), false), ((4, 0), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 0), true), ((1, 1), true), ((2, 2), false), ((4, 0), true)} : Clause V) ∈ run8 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n5
    · exact (hne rfl).elim
    · exact p11
    · exact n17
  have n2 : UPForces G8 A8 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p6
  have n14 : UPForces G8 A8 ((3, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6
    · exact (hne rfl).elim
  have n18 : UPForces G8 A8 ((4, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((4, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p6
    · exact (hne rfl).elim
  have p20 : UPForces G8 A8 ((4, 3), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact n18
    · exact n19
    · exact (hne rfl).elim
  have n4 : UPForces G8 A8 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20
  have n16 : UPForces G8 A8 ((3, 3), false) := by
    refine UPForces.unit (D := ({((3, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p20
  have p1 : UPForces G8 A8 ((0, 0), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n2
    · exact n3
    · exact n4
  have p13 : UPForces G8 A8 ((3, 0), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n14
    · exact n15
    · exact n16
  refine ⟨({((0, 0), false), ((3, 0), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,0,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p1
  · exact p13
theorem proof9 : IsRUPRun (PHP 5 4) run9 := IsRUPRun.learn proof8 step8

def c9 : Clause V := ({((3, 0), false)} : Clause V)
def run10 := c9 :: run9
def G9 := PHP 5 4 ∪ {D | D ∈ run9}
def A9 := negLit '' (↑c9 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step9 : IsRUP G9 c9 := by
  show ∃ D ∈ G9, ∀ l ∈ D, UPForces G9 A9 (negLit l)
  have p13 : UPForces G9 A9 ((3, 0), true) := UPForces.hyp ⟨((3, 0), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n1 : UPForces G9 A9 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((3, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p13
  have n5 : UPForces G9 A9 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((3, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p13
  have n9 : UPForces G9 A9 ((2, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((3, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p13
  have n17 : UPForces G9 A9 ((4, 0), false) := by
    refine UPForces.unit (D := ({((3, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p13
    · exact (hne rfl).elim
  have n12 : UPForces G9 A9 ((2, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((3, 0), false)} : Clause V)) (Set.mem_union_right _ (show ({((2, 3), false), ((3, 0), false)} : Clause V) ∈ run9 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p13
  have n11 : UPForces G9 A9 ((2, 2), false) := by
    refine UPForces.unit (D := ({((1, 0), true), ((2, 2), false), ((4, 0), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 0), true), ((2, 2), false), ((4, 0), true)} : Clause V) ∈ run9 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n5
    · exact (hne rfl).elim
    · exact n17
  have p10 : UPForces G9 A9 ((2, 1), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n9
    · exact (hne rfl).elim
    · exact n11
    · exact n12
  have n2 : UPForces G9 A9 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((2, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10
  have n6 : UPForces G9 A9 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10
  have n18 : UPForces G9 A9 ((4, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((4, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p10
    · exact (hne rfl).elim
  have n7 : UPForces G9 A9 ((1, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((2, 1), false), ((4, 0), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 2), false), ((2, 1), false), ((4, 0), true)} : Clause V) ∈ run9 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p10
    · exact n17
  have p8 : UPForces G9 A9 ((1, 3), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n5
    · exact n6
    · exact n7
    · exact (hne rfl).elim
  have n4 : UPForces G9 A9 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((1, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p8
  have n20 : UPForces G9 A9 ((4, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8
    · exact (hne rfl).elim
  have p3 : UPForces G9 A9 ((0, 2), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n1
    · exact n2
    · exact (hne rfl).elim
    · exact n4
  have p19 : UPForces G9 A9 ((4, 2), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact n18
    · exact (hne rfl).elim
    · exact n20
  refine ⟨({((0, 2), false), ((4, 2), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,2,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p3
  · exact p19
theorem proof10 : IsRUPRun (PHP 5 4) run10 := IsRUPRun.learn proof9 step9

def c10 : Clause V := ({((2, 3), false)} : Clause V)
def run11 := c10 :: run10
def G10 := PHP 5 4 ∪ {D | D ∈ run10}
def A10 := negLit '' (↑c10 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step10 : IsRUP G10 c10 := by
  show ∃ D ∈ G10, ∀ l ∈ D, UPForces G10 A10 (negLit l)
  have p12 : UPForces G10 A10 ((2, 3), true) := UPForces.hyp ⟨((2, 3), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n4 : UPForces G10 A10 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((2, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p12
  have n8 : UPForces G10 A10 ((1, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((2, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p12
  have n16 : UPForces G10 A10 ((3, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((3, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p12
    · exact (hne rfl).elim
  have n20 : UPForces G10 A10 ((4, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p12
    · exact (hne rfl).elim
  have n2 : UPForces G10 A10 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 3), true), ((4, 3), true)} : Clause V)) (Set.mem_union_right _ (show ({((0, 1), false), ((1, 3), true), ((4, 3), true)} : Clause V) ∈ run10 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n8
    · exact n20
  have n13 : UPForces G10 A10 ((3, 0), false) := by
    refine UPForces.unit (D := ({((2, 3), false), ((3, 0), false)} : Clause V)) (Set.mem_union_right _ (show ({((2, 3), false), ((3, 0), false)} : Clause V) ∈ run10 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p12
    · exact (hne rfl).elim
  have n14 : UPForces G10 A10 ((3, 1), false) := by
    refine UPForces.unit (D := ({((1, 3), true), ((3, 1), false), ((4, 3), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 3), true), ((3, 1), false), ((4, 3), true)} : Clause V) ∈ run10 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n8
    · exact (hne rfl).elim
    · exact n20
  have p15 : UPForces G10 A10 ((3, 2), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n13
    · exact n14
    · exact (hne rfl).elim
    · exact n16
  have n3 : UPForces G10 A10 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15
  have n7 : UPForces G10 A10 ((1, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15
  have n19 : UPForces G10 A10 ((4, 2), false) := by
    refine UPForces.unit (D := ({((3, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p15
    · exact (hne rfl).elim
  have p1 : UPForces G10 A10 ((0, 0), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n2
    · exact n3
    · exact n4
  have n5 : UPForces G10 A10 ((1, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((1, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1
    · exact (hne rfl).elim
  have n17 : UPForces G10 A10 ((4, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1
    · exact (hne rfl).elim
  have p6 : UPForces G10 A10 ((1, 1), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n5
    · exact (hne rfl).elim
    · exact n7
    · exact n8
  have p18 : UPForces G10 A10 ((4, 1), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact (hne rfl).elim
    · exact n19
    · exact n20
  refine ⟨({((1, 1), false), ((4, 1), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,1,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p6
  · exact p18
theorem proof11 : IsRUPRun (PHP 5 4) run11 := IsRUPRun.learn proof10 step10

def c11 : Clause V := ({((0, 0), false)} : Clause V)
def run12 := c11 :: run11
def G11 := PHP 5 4 ∪ {D | D ∈ run11}
def A11 := negLit '' (↑c11 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step11 : IsRUP G11 c11 := by
  show ∃ D ∈ G11, ∀ l ∈ D, UPForces G11 A11 (negLit l)
  have p1 : UPForces G11 A11 ((0, 0), true) := UPForces.hyp ⟨((0, 0), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n5 : UPForces G11 A11 ((1, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((1, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1
    · exact (hne rfl).elim
  have n9 : UPForces G11 A11 ((2, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((2, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1
    · exact (hne rfl).elim
  have n13 : UPForces G11 A11 ((3, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((3, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1
    · exact (hne rfl).elim
  have n17 : UPForces G11 A11 ((4, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p1
    · exact (hne rfl).elim
  have n11 : UPForces G11 A11 ((2, 2), false) := by
    refine UPForces.unit (D := ({((1, 0), true), ((2, 2), false), ((4, 0), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 0), true), ((2, 2), false), ((4, 0), true)} : Clause V) ∈ run11 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n5
    · exact (hne rfl).elim
    · exact n17
  have n12 : UPForces G11 A11 ((2, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false)} : Clause V)) (Set.mem_union_right _ (show ({((2, 3), false)} : Clause V) ∈ run11 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have p10 : UPForces G11 A11 ((2, 1), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n9
    · exact (hne rfl).elim
    · exact n11
    · exact n12
  have n6 : UPForces G11 A11 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p10
  have n14 : UPForces G11 A11 ((3, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p10
    · exact (hne rfl).elim
  have n18 : UPForces G11 A11 ((4, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((4, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p10
    · exact (hne rfl).elim
  have n7 : UPForces G11 A11 ((1, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((2, 1), false), ((4, 0), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 2), false), ((2, 1), false), ((4, 0), true)} : Clause V) ∈ run11 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact p10
    · exact n17
  have p8 : UPForces G11 A11 ((1, 3), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n5
    · exact n6
    · exact n7
    · exact (hne rfl).elim
  have n16 : UPForces G11 A11 ((3, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((3, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8
    · exact (hne rfl).elim
  have n20 : UPForces G11 A11 ((4, 3), false) := by
    refine UPForces.unit (D := ({((1, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p8
    · exact (hne rfl).elim
  have p15 : UPForces G11 A11 ((3, 2), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n13
    · exact n14
    · exact (hne rfl).elim
    · exact n16
  have p19 : UPForces G11 A11 ((4, 2), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact n18
    · exact (hne rfl).elim
    · exact n20
  refine ⟨({((3, 2), false), ((4, 2), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,2,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p15
  · exact p19
theorem proof12 : IsRUPRun (PHP 5 4) run12 := IsRUPRun.learn proof11 step11

def c12 : Clause V := ({((0, 3), false)} : Clause V)
def run13 := c12 :: run12
def G12 := PHP 5 4 ∪ {D | D ∈ run12}
def A12 := negLit '' (↑c12 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step12 : IsRUP G12 c12 := by
  show ∃ D ∈ G12, ∀ l ∈ D, UPForces G12 A12 (negLit l)
  have p4 : UPForces G12 A12 ((0, 3), true) := UPForces.hyp ⟨((0, 3), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n8 : UPForces G12 A12 ((1, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((1, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4
    · exact (hne rfl).elim
  have n12 : UPForces G12 A12 ((2, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((2, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4
    · exact (hne rfl).elim
  have n16 : UPForces G12 A12 ((3, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((3, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4
    · exact (hne rfl).elim
  have n20 : UPForces G12 A12 ((4, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false), ((4, 3), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,3,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p4
    · exact (hne rfl).elim
  have n14 : UPForces G12 A12 ((3, 1), false) := by
    refine UPForces.unit (D := ({((1, 3), true), ((3, 1), false), ((4, 3), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 3), true), ((3, 1), false), ((4, 3), true)} : Clause V) ∈ run12 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact n8
    · exact (hne rfl).elim
    · exact n20
  have n13 : UPForces G12 A12 ((3, 0), false) := by
    refine UPForces.unit (D := ({((3, 0), false)} : Clause V)) (Set.mem_union_right _ (show ({((3, 0), false)} : Clause V) ∈ run12 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have p15 : UPForces G12 A12 ((3, 2), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n13
    · exact n14
    · exact (hne rfl).elim
    · exact n16
  have n7 : UPForces G12 A12 ((1, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15
  have n11 : UPForces G12 A12 ((2, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15
  have n19 : UPForces G12 A12 ((4, 2), false) := by
    refine UPForces.unit (D := ({((3, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p15
    · exact (hne rfl).elim
  have n6 : UPForces G12 A12 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((2, 2), true), ((2, 3), true), ((4, 2), true)} : Clause V)) (Set.mem_union_right _ (show ({((1, 1), false), ((2, 2), true), ((2, 3), true), ((4, 2), true)} : Clause V) ∈ run12 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n11
    · exact n12
    · exact n19
  have p5 : UPForces G12 A12 ((1, 0), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n6
    · exact n7
    · exact n8
  have n9 : UPForces G12 A12 ((2, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((2, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5
    · exact (hne rfl).elim
  have n17 : UPForces G12 A12 ((4, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p5
    · exact (hne rfl).elim
  have p10 : UPForces G12 A12 ((2, 1), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n9
    · exact (hne rfl).elim
    · exact n11
    · exact n12
  have p18 : UPForces G12 A12 ((4, 1), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact (hne rfl).elim
    · exact n19
    · exact n20
  refine ⟨({((2, 1), false), ((4, 1), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,1,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p10
  · exact p18
theorem proof13 : IsRUPRun (PHP 5 4) run13 := IsRUPRun.learn proof12 step12

def c13 : Clause V := ({((3, 2), false)} : Clause V)
def run14 := c13 :: run13
def G13 := PHP 5 4 ∪ {D | D ∈ run13}
def A13 := negLit '' (↑c13 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step13 : IsRUP G13 c13 := by
  show ∃ D ∈ G13, ∀ l ∈ D, UPForces G13 A13 (negLit l)
  have p15 : UPForces G13 A13 ((3, 2), true) := UPForces.hyp ⟨((3, 2), false), Finset.mem_coe.2 (by decide), rfl⟩
  have n3 : UPForces G13 A13 ((0, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15
  have n7 : UPForces G13 A13 ((1, 2), false) := by
    refine UPForces.unit (D := ({((1, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15
  have n11 : UPForces G13 A13 ((2, 2), false) := by
    refine UPForces.unit (D := ({((2, 2), false), ((3, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p15
  have n19 : UPForces G13 A13 ((4, 2), false) := by
    refine UPForces.unit (D := ({((3, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p15
    · exact (hne rfl).elim
  have n12 : UPForces G13 A13 ((2, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false)} : Clause V)) (Set.mem_union_right _ (show ({((2, 3), false)} : Clause V) ∈ run13 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have n1 : UPForces G13 A13 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false)} : Clause V)) (Set.mem_union_right _ (show ({((0, 0), false)} : Clause V) ∈ run13 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have n4 : UPForces G13 A13 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false)} : Clause V)) (Set.mem_union_right _ (show ({((0, 3), false)} : Clause V) ∈ run13 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have p2 : UPForces G13 A13 ((0, 1), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n1
    · exact (hne rfl).elim
    · exact n3
    · exact n4
  have n6 : UPForces G13 A13 ((1, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((1, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2
    · exact (hne rfl).elim
  have n10 : UPForces G13 A13 ((2, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((2, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2
    · exact (hne rfl).elim
  have n18 : UPForces G13 A13 ((4, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((4, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p2
    · exact (hne rfl).elim
  have p9 : UPForces G13 A13 ((2, 0), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n10
    · exact n11
    · exact n12
  have n5 : UPForces G13 A13 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((2, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p9
  have n17 : UPForces G13 A13 ((4, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p9
    · exact (hne rfl).elim
  have p8 : UPForces G13 A13 ((1, 3), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n5
    · exact n6
    · exact n7
    · exact (hne rfl).elim
  have p20 : UPForces G13 A13 ((4, 3), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact n18
    · exact n19
    · exact (hne rfl).elim
  refine ⟨({((1, 3), false), ((4, 3), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,3,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p8
  · exact p20
theorem proof14 : IsRUPRun (PHP 5 4) run14 := IsRUPRun.learn proof13 step13

def c14 : Clause V := (∅ : Clause V)
def run15 := c14 :: run14
def G14 := PHP 5 4 ∪ {D | D ∈ run14}
def A14 := negLit '' (↑c14 : Set (Literal V))
set_option maxRecDepth 10000 in
theorem step14 : IsRUP G14 c14 := by
  show ∃ D ∈ G14, ∀ l ∈ D, UPForces G14 A14 (negLit l)
  have n13 : UPForces G14 A14 ((3, 0), false) := by
    refine UPForces.unit (D := ({((3, 0), false)} : Clause V)) (Set.mem_union_right _ (show ({((3, 0), false)} : Clause V) ∈ run14 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have n12 : UPForces G14 A14 ((2, 3), false) := by
    refine UPForces.unit (D := ({((2, 3), false)} : Clause V)) (Set.mem_union_right _ (show ({((2, 3), false)} : Clause V) ∈ run14 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have n1 : UPForces G14 A14 ((0, 0), false) := by
    refine UPForces.unit (D := ({((0, 0), false)} : Clause V)) (Set.mem_union_right _ (show ({((0, 0), false)} : Clause V) ∈ run14 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have n4 : UPForces G14 A14 ((0, 3), false) := by
    refine UPForces.unit (D := ({((0, 3), false)} : Clause V)) (Set.mem_union_right _ (show ({((0, 3), false)} : Clause V) ∈ run14 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have n15 : UPForces G14 A14 ((3, 2), false) := by
    refine UPForces.unit (D := ({((3, 2), false)} : Clause V)) (Set.mem_union_right _ (show ({((3, 2), false)} : Clause V) ∈ run14 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    obtain rfl := hl
    exact (hne rfl).elim
  have n16 : UPForces G14 A14 ((3, 3), false) := by
    refine UPForces.unit (D := ({((0, 0), true), ((3, 3), false)} : Clause V)) (Set.mem_union_right _ (show ({((0, 0), true), ((3, 3), false)} : Clause V) ∈ run14 from by decide +kernel)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact n1
    · exact (hne rfl).elim
  have p14 : UPForces G14 A14 ((3, 1), true) := by
    refine UPForces.unit (D := ({((3, 0), true), ((3, 1), true), ((3, 2), true), ((3, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨3, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n13
    · exact (hne rfl).elim
    · exact n15
    · exact n16
  have n2 : UPForces G14 A14 ((0, 1), false) := by
    refine UPForces.unit (D := ({((0, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p14
  have n6 : UPForces G14 A14 ((1, 1), false) := by
    refine UPForces.unit (D := ({((1, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p14
  have n10 : UPForces G14 A14 ((2, 1), false) := by
    refine UPForces.unit (D := ({((2, 1), false), ((3, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,3,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p14
  have n18 : UPForces G14 A14 ((4, 1), false) := by
    refine UPForces.unit (D := ({((3, 1), false), ((4, 1), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨3,4,1,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p14
    · exact (hne rfl).elim
  have p3 : UPForces G14 A14 ((0, 2), true) := by
    refine UPForces.unit (D := ({((0, 0), true), ((0, 1), true), ((0, 2), true), ((0, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨0, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n1
    · exact n2
    · exact (hne rfl).elim
    · exact n4
  have n7 : UPForces G14 A14 ((1, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((1, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,1,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3
    · exact (hne rfl).elim
  have n11 : UPForces G14 A14 ((2, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((2, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,2,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3
    · exact (hne rfl).elim
  have n19 : UPForces G14 A14 ((4, 2), false) := by
    refine UPForces.unit (D := ({((0, 2), false), ((4, 2), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨0,4,2,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p3
    · exact (hne rfl).elim
  have p9 : UPForces G14 A14 ((2, 0), true) := by
    refine UPForces.unit (D := ({((2, 0), true), ((2, 1), true), ((2, 2), true), ((2, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨2, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact n10
    · exact n11
    · exact n12
  have n5 : UPForces G14 A14 ((1, 0), false) := by
    refine UPForces.unit (D := ({((1, 0), false), ((2, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨1,2,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact (hne rfl).elim
    · exact p9
  have n17 : UPForces G14 A14 ((4, 0), false) := by
    refine UPForces.unit (D := ({((2, 0), false), ((4, 0), false)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_right _ ⟨2,4,0,by decide,by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact p9
    · exact (hne rfl).elim
  have p8 : UPForces G14 A14 ((1, 3), true) := by
    refine UPForces.unit (D := ({((1, 0), true), ((1, 1), true), ((1, 2), true), ((1, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨1, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n5
    · exact n6
    · exact n7
    · exact (hne rfl).elim
  have p20 : UPForces G14 A14 ((4, 3), true) := by
    refine UPForces.unit (D := ({((4, 0), true), ((4, 1), true), ((4, 2), true), ((4, 3), true)} : Clause V)) (Set.mem_union_left _ (Set.mem_union_left _ ⟨4, by decide⟩)) (by decide) ?_
    intro z hl hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n17
    · exact n18
    · exact n19
    · exact (hne rfl).elim
  refine ⟨({((1, 3), false), ((4, 3), false)} : Clause V), Set.mem_union_left _ (Set.mem_union_right _ ⟨1,4,3,by decide,by decide⟩), ?_⟩
  intro z hl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl
  · exact p8
  · exact p20
theorem proof15 : IsRUPRun (PHP 5 4) run15 := IsRUPRun.learn proof14 step14

theorem upper : ∃ ρ : List (Clause V), IsRUPRun (PHP 5 4) ρ ∧ ∅ ∈ ρ ∧ ρ.length ≤ 15 :=
  ⟨run15,proof15,List.Mem.head _,by decide⟩
end PEqualNP.Outside.L_meta_9248
