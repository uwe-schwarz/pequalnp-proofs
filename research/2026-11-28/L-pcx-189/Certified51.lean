import PEqualNP.Defs.ProofComplexityResK

namespace PEqualNP.Outside.L_pcx_189_bound

open PEqualNP.ProofComplexity

abbrev VV : Type := Fin 4 × Fin 3


theorem kline_inj {V : Type} [DecidableEq V] :
    Function.Injective (fun l : Literal V => ({l} : KTerm V)) :=
  fun _ _ h => Finset.singleton_injective h

theorem unitc {V : Type} [DecidableEq V] (C : Clause V) : ∀ T ∈ kLineOfClause C, T.card ≤ 2 := by
  intro T hT
  simp only [kLineOfClause, Finset.mem_image] at hT
  obtain ⟨l, _, rfl⟩ := hT
  simp

def c0 : Clause VV := ({((0, 0), true), ((0, 1), true), ((0, 2), true)} : Clause VV)

def k0 : KLine VV := kLineOfClause c0

def c1 : Clause VV := ({((1, 0), true), ((1, 1), true), ((1, 2), true)} : Clause VV)

def k1 : KLine VV := kLineOfClause c1

def c2 : Clause VV := ({((2, 0), true), ((2, 1), true), ((2, 2), true)} : Clause VV)

def k2 : KLine VV := kLineOfClause c2

def c3 : Clause VV := ({((3, 0), true), ((3, 1), true), ((3, 2), true)} : Clause VV)

def k3 : KLine VV := kLineOfClause c3

def c4 : Clause VV := ({((0, 0), false), ((1, 0), false)} : Clause VV)

def k4 : KLine VV := kLineOfClause c4

def c5 : Clause VV := ({((0, 0), false), ((2, 0), false)} : Clause VV)

def k5 : KLine VV := kLineOfClause c5

def c6 : Clause VV := ({((0, 0), false), ((3, 0), false)} : Clause VV)

def k6 : KLine VV := kLineOfClause c6

def c7 : Clause VV := ({((1, 0), false), ((2, 0), false)} : Clause VV)

def k7 : KLine VV := kLineOfClause c7

def c8 : Clause VV := ({((1, 0), false), ((3, 0), false)} : Clause VV)

def k8 : KLine VV := kLineOfClause c8

def c9 : Clause VV := ({((2, 0), false), ((3, 0), false)} : Clause VV)

def k9 : KLine VV := kLineOfClause c9

def c10 : Clause VV := ({((0, 1), false), ((1, 1), false)} : Clause VV)

def k10 : KLine VV := kLineOfClause c10

def c11 : Clause VV := ({((0, 1), false), ((2, 1), false)} : Clause VV)

def k11 : KLine VV := kLineOfClause c11

def c12 : Clause VV := ({((0, 1), false), ((3, 1), false)} : Clause VV)

def k12 : KLine VV := kLineOfClause c12

def c13 : Clause VV := ({((1, 1), false), ((2, 1), false)} : Clause VV)

def k13 : KLine VV := kLineOfClause c13

def c14 : Clause VV := ({((1, 1), false), ((3, 1), false)} : Clause VV)

def k14 : KLine VV := kLineOfClause c14

def c15 : Clause VV := ({((2, 1), false), ((3, 1), false)} : Clause VV)

def k15 : KLine VV := kLineOfClause c15

def c16 : Clause VV := ({((0, 2), false), ((1, 2), false)} : Clause VV)

def k16 : KLine VV := kLineOfClause c16

def c17 : Clause VV := ({((0, 2), false), ((2, 2), false)} : Clause VV)

def k17 : KLine VV := kLineOfClause c17

def c18 : Clause VV := ({((0, 2), false), ((3, 2), false)} : Clause VV)

def k18 : KLine VV := kLineOfClause c18

def c19 : Clause VV := ({((1, 2), false), ((2, 2), false)} : Clause VV)

def k19 : KLine VV := kLineOfClause c19

def c20 : Clause VV := ({((1, 2), false), ((3, 2), false)} : Clause VV)

def k20 : KLine VV := kLineOfClause c20

def c21 : Clause VV := ({((2, 2), false), ((3, 2), false)} : Clause VV)

def k21 : KLine VV := kLineOfClause c21

def p0 : List (KLine VV) := [k0]

def p1 : List (KLine VV) := k1 :: p0

def p2 : List (KLine VV) := k2 :: p1

def p3 : List (KLine VV) := k3 :: p2

def p4 : List (KLine VV) := k4 :: p3

def p5 : List (KLine VV) := k5 :: p4

def p6 : List (KLine VV) := k6 :: p5

def p7 : List (KLine VV) := k7 :: p6

def p8 : List (KLine VV) := k8 :: p7

def p9 : List (KLine VV) := k9 :: p8

def p10 : List (KLine VV) := k10 :: p9

def p11 : List (KLine VV) := k11 :: p10

def p12 : List (KLine VV) := k12 :: p11

def p13 : List (KLine VV) := k13 :: p12

def p14 : List (KLine VV) := k14 :: p13

def p15 : List (KLine VV) := k15 :: p14

def p16 : List (KLine VV) := k16 :: p15

def p17 : List (KLine VV) := k17 :: p16

def p18 : List (KLine VV) := k18 :: p17

def p19 : List (KLine VV) := k19 :: p18

def p20 : List (KLine VV) := k20 :: p19

def p21 : List (KLine VV) := k21 :: p20

set_option maxRecDepth 100000 in
theorem d0 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p0 :=
  IsResKDerivation.ax IsResKDerivation.nil ⟨c0, Set.mem_union_left _ ⟨0, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d1 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p1 :=
  IsResKDerivation.ax d0 ⟨c1, Set.mem_union_left _ ⟨1, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d2 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p2 :=
  IsResKDerivation.ax d1 ⟨c2, Set.mem_union_left _ ⟨2, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d3 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p3 :=
  IsResKDerivation.ax d2 ⟨c3, Set.mem_union_left _ ⟨3, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d4 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p4 :=
  IsResKDerivation.ax d3 ⟨c4, Set.mem_union_right _ ⟨0, 1, 0, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d5 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p5 :=
  IsResKDerivation.ax d4 ⟨c5, Set.mem_union_right _ ⟨0, 2, 0, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d6 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p6 :=
  IsResKDerivation.ax d5 ⟨c6, Set.mem_union_right _ ⟨0, 3, 0, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d7 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p7 :=
  IsResKDerivation.ax d6 ⟨c7, Set.mem_union_right _ ⟨1, 2, 0, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d8 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p8 :=
  IsResKDerivation.ax d7 ⟨c8, Set.mem_union_right _ ⟨1, 3, 0, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d9 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p9 :=
  IsResKDerivation.ax d8 ⟨c9, Set.mem_union_right _ ⟨2, 3, 0, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d10 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p10 :=
  IsResKDerivation.ax d9 ⟨c10, Set.mem_union_right _ ⟨0, 1, 1, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d11 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p11 :=
  IsResKDerivation.ax d10 ⟨c11, Set.mem_union_right _ ⟨0, 2, 1, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d12 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p12 :=
  IsResKDerivation.ax d11 ⟨c12, Set.mem_union_right _ ⟨0, 3, 1, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d13 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p13 :=
  IsResKDerivation.ax d12 ⟨c13, Set.mem_union_right _ ⟨1, 2, 1, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d14 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p14 :=
  IsResKDerivation.ax d13 ⟨c14, Set.mem_union_right _ ⟨1, 3, 1, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d15 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p15 :=
  IsResKDerivation.ax d14 ⟨c15, Set.mem_union_right _ ⟨2, 3, 1, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d16 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p16 :=
  IsResKDerivation.ax d15 ⟨c16, Set.mem_union_right _ ⟨0, 1, 2, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d17 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p17 :=
  IsResKDerivation.ax d16 ⟨c17, Set.mem_union_right _ ⟨0, 2, 2, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d18 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p18 :=
  IsResKDerivation.ax d17 ⟨c18, Set.mem_union_right _ ⟨0, 3, 2, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d19 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p19 :=
  IsResKDerivation.ax d18 ⟨c19, Set.mem_union_right _ ⟨1, 2, 2, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d20 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p20 :=
  IsResKDerivation.ax d19 ⟨c20, Set.mem_union_right _ ⟨1, 3, 2, by decide, by decide +kernel⟩, rfl⟩ (unitc _)

set_option maxRecDepth 100000 in
theorem d21 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p21 :=
  IsResKDerivation.ax d20 ⟨c21, Set.mem_union_right _ ⟨2, 3, 2, by decide, by decide +kernel⟩, rfl⟩ (unitc _)


set_option maxRecDepth 100000

def k22 : KLine VV := {({((0, 0), false), ((1, 0), false)} : KTerm VV), ({((3, 0), false)} : KTerm VV)}
def p22 : List (KLine VV) := k22 :: p21
theorem d22 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p22 := by
  apply IsResKDerivation.andIntro (C := k6) (D := k8) d21 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))
  · exact ⟨({((0, 0), false)} : KTerm VV), ({((1, 0), false)} : KTerm VV), by decide +kernel⟩
  · simp only [k22, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k23 : KLine VV := {({((2, 1), false)} : KTerm VV), ({((3, 0), true)} : KTerm VV), ({((3, 2), true)} : KTerm VV)}
def p23 : List (KLine VV) := k23 :: p22
theorem d23 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p23 := by
  apply IsResKDerivation.cut (C := k15) (D := k3) d22 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))
  · refine ⟨({((3, 1), false)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k24 : KLine VV := {({((0, 1), false), ((1, 1), false)} : KTerm VV), ({((3, 1), false)} : KTerm VV)}
def p24 : List (KLine VV) := k24 :: p23
theorem d24 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p24 := by
  apply IsResKDerivation.andIntro (C := k12) (D := k14) d23 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))
  · exact ⟨({((0, 1), false)} : KTerm VV), ({((1, 1), false)} : KTerm VV), by decide +kernel⟩
  · simp only [k24, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k25 : KLine VV := {({((1, 2), false)} : KTerm VV), ({((2, 2), false), ((3, 2), false)} : KTerm VV)}
def p25 : List (KLine VV) := k25 :: p24
theorem d25 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p25 := by
  apply IsResKDerivation.andIntro (C := k19) (D := k20) d24 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  · exact ⟨({((2, 2), false)} : KTerm VV), ({((3, 2), false)} : KTerm VV), by decide +kernel⟩
  · simp only [k25, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k26 : KLine VV := {({((0, 2), false)} : KTerm VV), ({((2, 2), false), ((3, 2), false)} : KTerm VV)}
def p26 : List (KLine VV) := k26 :: p25
theorem d26 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p26 := by
  apply IsResKDerivation.andIntro (C := k17) (D := k18) d25 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
  · exact ⟨({((2, 2), false)} : KTerm VV), ({((3, 2), false)} : KTerm VV), by decide +kernel⟩
  · simp only [k26, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k27 : KLine VV := {({((2, 0), true)} : KTerm VV), ({((2, 2), true)} : KTerm VV), ({((3, 0), true)} : KTerm VV), ({((3, 2), true)} : KTerm VV)}
def p27 : List (KLine VV) := k27 :: p26
theorem d27 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p27 := by
  apply IsResKDerivation.cut (C := k2) (D := k23) d26 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  · refine ⟨({((2, 1), true)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k28 : KLine VV := {({((0, 1), false), ((1, 1), false)} : KTerm VV), ({((3, 0), true)} : KTerm VV), ({((3, 2), true)} : KTerm VV)}
def p28 : List (KLine VV) := k28 :: p27
theorem d28 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p28 := by
  apply IsResKDerivation.cut (C := k24) (D := k3) d27 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))
  · refine ⟨({((3, 1), false)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k29 : KLine VV := {({((0, 2), false)} : KTerm VV), ({((1, 0), true)} : KTerm VV), ({((1, 1), true)} : KTerm VV)}
def p29 : List (KLine VV) := k29 :: p28
theorem d29 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p29 := by
  apply IsResKDerivation.cut (C := k1) (D := k16) d28 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))
  · refine ⟨({((1, 2), true)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k30 : KLine VV := {({((0, 0), true)} : KTerm VV), ({((0, 1), true)} : KTerm VV), ({((2, 2), false), ((3, 2), false)} : KTerm VV)}
def p30 : List (KLine VV) := k30 :: p29
theorem d30 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p30 := by
  apply IsResKDerivation.cut (C := k0) (D := k26) d29 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  · refine ⟨({((0, 2), true)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k31 : KLine VV := {({((0, 1), false), ((1, 1), false)} : KTerm VV), ({((2, 1), false)} : KTerm VV)}
def p31 : List (KLine VV) := k31 :: p30
theorem d31 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p31 := by
  apply IsResKDerivation.andIntro (C := k11) (D := k13) d30 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))
  · exact ⟨({((0, 1), false)} : KTerm VV), ({((1, 1), false)} : KTerm VV), by decide +kernel⟩
  · simp only [k31, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k32 : KLine VV := {({((0, 0), false), ((1, 0), false)} : KTerm VV), ({((2, 0), false)} : KTerm VV)}
def p32 : List (KLine VV) := k32 :: p31
theorem d32 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p32 := by
  apply IsResKDerivation.andIntro (C := k5) (D := k7) d31 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))
  · exact ⟨({((0, 0), false)} : KTerm VV), ({((1, 0), false)} : KTerm VV), by decide +kernel⟩
  · simp only [k32, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k33 : KLine VV := {({((0, 1), false), ((1, 1), false)} : KTerm VV), ({((2, 0), false)} : KTerm VV), ({((3, 2), true)} : KTerm VV)}
def p33 : List (KLine VV) := k33 :: p32
theorem d33 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p33 := by
  apply IsResKDerivation.cut (C := k28) (D := k9) d32 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))
  · refine ⟨({((3, 0), true)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k34 : KLine VV := {({((1, 0), true)} : KTerm VV), ({((1, 1), true)} : KTerm VV), ({((2, 2), false), ((3, 2), false)} : KTerm VV)}
def p34 : List (KLine VV) := k34 :: p33
theorem d34 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p34 := by
  apply IsResKDerivation.cut (C := k1) (D := k25) d33 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  · refine ⟨({((1, 2), true)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k35 : KLine VV := {({((0, 0), true)} : KTerm VV), ({((1, 1), false)} : KTerm VV), ({((2, 2), false), ((3, 2), false)} : KTerm VV)}
def p35 : List (KLine VV) := k35 :: p34
theorem d35 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p35 := by
  apply IsResKDerivation.cut (C := k30) (D := k10) d34 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))
  · refine ⟨({((0, 1), true)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k36 : KLine VV := {({((0, 1), true)} : KTerm VV), ({((1, 0), false)} : KTerm VV), ({((2, 2), false), ((3, 2), false)} : KTerm VV)}
def p36 : List (KLine VV) := k36 :: p35
theorem d36 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p36 := by
  apply IsResKDerivation.cut (C := k4) (D := k30) d35 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  · refine ⟨({((0, 0), false)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k37 : KLine VV := {({((0, 0), true)} : KTerm VV), ({((0, 1), true)} : KTerm VV), ({((1, 0), true)} : KTerm VV), ({((1, 1), true)} : KTerm VV)}
def p37 : List (KLine VV) := k37 :: p36
theorem d37 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p37 := by
  apply IsResKDerivation.cut (C := k0) (D := k29) d36 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))))))))))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
  · refine ⟨({((0, 2), true)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k38 : KLine VV := {({((0, 1), false), ((1, 1), false)} : KTerm VV), ({((2, 0), true)} : KTerm VV), ({((2, 2), true)} : KTerm VV)}
def p38 : List (KLine VV) := k38 :: p37
theorem d38 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p38 := by
  apply IsResKDerivation.cut (C := k2) (D := k31) d37 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))))))))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  · refine ⟨({((2, 1), true)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k39 : KLine VV := {({((0, 0), false), ((1, 0), false)} : KTerm VV), ({((2, 0), false), ((3, 0), false)} : KTerm VV)}
def p39 : List (KLine VV) := k39 :: p38
theorem d39 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p39 := by
  apply IsResKDerivation.andIntro (C := k32) (D := k22) d38 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))
  · exact ⟨({((2, 0), false)} : KTerm VV), ({((3, 0), false)} : KTerm VV), by decide +kernel⟩
  · simp only [k39, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k40 : KLine VV := {({((0, 0), true)} : KTerm VV), ({((1, 0), true)} : KTerm VV), ({((2, 2), false), ((3, 2), false)} : KTerm VV)}
def p40 : List (KLine VV) := k40 :: p39
theorem d40 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p40 := by
  apply IsResKDerivation.cut (C := k35) (D := k34) d39 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  · refine ⟨({((1, 1), false)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k41 : KLine VV := {({((0, 1), false), ((1, 1), false)} : KTerm VV), ({((2, 0), true)} : KTerm VV), ({((3, 0), true)} : KTerm VV), ({((2, 2), true), ((3, 2), true)} : KTerm VV)}
def p41 : List (KLine VV) := k41 :: p40
theorem d41 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p41 := by
  apply IsResKDerivation.andIntro (C := k38) (D := k28) d40 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))
  · exact ⟨({((2, 2), true)} : KTerm VV), ({((3, 2), true)} : KTerm VV), by decide +kernel⟩
  · simp only [k41, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k42 : KLine VV := {({((0, 1), false), ((1, 1), false)} : KTerm VV), ({((2, 2), true)} : KTerm VV), ({((3, 2), true)} : KTerm VV)}
def p42 : List (KLine VV) := k42 :: p41
theorem d42 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p42 := by
  apply IsResKDerivation.cut (C := k33) (D := k38) d41 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  · refine ⟨({((2, 0), false)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k43 : KLine VV := {({((0, 1), true)} : KTerm VV), ({((1, 1), true)} : KTerm VV), ({((2, 2), false), ((3, 2), false)} : KTerm VV)}
def p43 : List (KLine VV) := k43 :: p42
theorem d43 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p43 := by
  apply IsResKDerivation.cut (C := k36) (D := k34) d42 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  · refine ⟨({((1, 0), false)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.mem_singleton, forall_eq]
    decide +kernel

def k44 : KLine VV := {({((0, 1), false), ((1, 1), false)} : KTerm VV), ({((2, 0), true)} : KTerm VV), ({((3, 0), true)} : KTerm VV)}
def p44 : List (KLine VV) := k44 :: p43
theorem d44 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p44 := by
  apply IsResKDerivation.cut (C := k41) (D := k21) d43 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))))
  · refine ⟨({((2, 2), true), ((3, 2), true)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k45 : KLine VV := {({((0, 1), true)} : KTerm VV), ({((1, 1), true)} : KTerm VV), ({((2, 0), true)} : KTerm VV), ({((3, 0), true)} : KTerm VV)}
def p45 : List (KLine VV) := k45 :: p44
theorem d45 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p45 := by
  apply IsResKDerivation.cut (C := k43) (D := k27) d44 (List.Mem.tail _ (List.Mem.head _)) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))))))
  · refine ⟨({((2, 2), false), ((3, 2), false)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k46 : KLine VV := {({((0, 0), true)} : KTerm VV), ({((1, 0), true)} : KTerm VV), ({((2, 2), true)} : KTerm VV), ({((3, 2), true)} : KTerm VV)}
def p46 : List (KLine VV) := k46 :: p45
theorem d46 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p46 := by
  apply IsResKDerivation.cut (C := k42) (D := k37) d45 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  · refine ⟨({((0, 1), false), ((1, 1), false)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k47 : KLine VV := {({((2, 0), true)} : KTerm VV), ({((3, 0), true)} : KTerm VV)}
def p47 : List (KLine VV) := k47 :: p46
theorem d47 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p47 := by
  apply IsResKDerivation.cut (C := k44) (D := k45) d46 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) (List.Mem.tail _ (List.Mem.head _))
  · refine ⟨({((0, 1), false), ((1, 1), false)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k48 : KLine VV := {({((0, 0), true)} : KTerm VV), ({((1, 0), true)} : KTerm VV)}
def p48 : List (KLine VV) := k48 :: p47
theorem d48 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p48 := by
  apply IsResKDerivation.cut (C := k40) (D := k46) d47 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) (List.Mem.tail _ (List.Mem.head _))
  · refine ⟨({((2, 2), false), ((3, 2), false)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k49 : KLine VV := {({((2, 0), false), ((3, 0), false)} : KTerm VV)}
def p49 : List (KLine VV) := k49 :: p48
theorem d49 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p49 := by
  apply IsResKDerivation.cut (C := k39) (D := k48) d48 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))) (List.Mem.head _)
  · refine ⟨({((0, 0), false), ((1, 0), false)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

def k50 : KLine VV := ∅
def p50 : List (KLine VV) := k50 :: p49
theorem d50 : IsResKDerivation 2 ((fun C => kLineOfClause C) '' PHP 4 3) p50 := by
  apply IsResKDerivation.cut (C := k49) (D := k47) d49 (List.Mem.head _) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  · refine ⟨({((2, 0), false), ((3, 0), false)} : KTerm VV), by decide +kernel, by simp, ?_, by decide +kernel⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    decide +kernel

theorem certified : ∃ π : List (KLine VV), IsResKRefutation 2 (PHP 4 3) π ∧ π.length ≤ 51 :=
  ⟨p50, ⟨d50, List.Mem.head _⟩, by decide +kernel⟩

end PEqualNP.Outside.L_pcx_189_bound
