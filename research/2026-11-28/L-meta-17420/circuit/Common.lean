import PEqualNP.Outside.L_meta_2264
import PEqualNP.Outside.L_meta_1490
import PEqualNP.Outside.L_meta_5857
import PEqualNP.Outside.L_meta_17253
import PEqualNP.Outside.L_meta_17747
import PEqualNP.Outside.L_meta_17928
import PEqualNP.Outside.L_meta_18392

namespace PEqualNP.Outside.L_meta_17420.CircuitBounds

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.EdgeOwnership
  PEqualNP.MetaComplexity.NestedCover

abbrev G := edgeGraph 11 [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),
  (4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
abbrev U (C : Circuit) := Ustar G C
abbrev emptyT (C : Circuit) := (centreless G C).card
abbrev dirty (C : Circuit) := (junk G C).card
abbrev extra (C : Circuit) := (orN G C \ lam G C).card
abbrev centered (C : Circuit) := (tops G C \ centreless G C).card
abbrev charge (C : Circuit) := 2 * emptyT C + dirty C + extra C

theorem facts (C : Circuit) (small : C.size ≤ 21) (least : IsLeastAO G C)
    (top : TopForm G C) (junk2 : 2 ≤ dirty C) (t : ℕ)
    (balance : charge C = (U C).card + t) (tight : charge C < 2 * (U C).card) :
    3 ≤ (U C).card ∧ centered C + t ≤ 6 ∧
    (∀ K : Finset (Fin 11), IsMinCover (G.deleteEdges ↑(U C)) K → K.card + t ≤ 6) ∧
    1 ≤ extra C ∧ (emptyT C = 0 → 2 ≤ extra C) := by
  have ledger := (PEqualNP.Outside.L_meta_17747 C least top)
  obtain ⟨size, covers, _⟩ := ledger
  change 16 + centered C + 2 * emptyT C + dirty C + extra C ≤ C.size + (U C).card + 1 at size
  have cap : centered C + t ≤ 6 := by unfold charge at balance; omega
  have low : 3 ≤ (U C).card := by
    by_contra! bad
    have u2 : (U C).card = 2 := by unfold charge at tight; omega
    have nil : emptyT C = 0 := by unfold charge at tight; omega
    have emp : centreless G C = ∅ := Finset.card_eq_zero.mp nil
    have bd : dirty C + extra C ≤ 3 := by unfold charge at tight; omega
    exact PEqualNP.Outside.L_meta_17928 C least top small u2 emp junk2 bd
  have ev := PEqualNP.Outside.L_meta_18392 C least top junk2 low
  change (extra C = 0 ∨ extra C = 1 ∧ emptyT C = 0) → 2 * (U C).card ≤ charge C at ev
  have h : ¬(extra C = 0 ∨ extra C = 1 ∧ emptyT C = 0) := fun bad => (Nat.not_le_of_lt tight) (ev bad)
  exact ⟨low, cap, fun K hK => Nat.le_trans (Nat.add_le_add_right (covers K hK) t) cap, by omega, by omega⟩

private def edgePairs : List (Fin 11 × Fin 11) :=
  [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),
   (4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]

private def missed (K : Finset (Fin 11)) : Finset (Sym2 (Fin 11)) :=
  (edgePairs.toFinset.filter (fun p => p.1 ∉ K ∧ p.2 ∉ K)).image (fun p => s(p.1,p.2))

private theorem listed : ∀ p ∈ edgePairs, G.Adj p.1 p.2 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem smallCoverMisses : ∀ K : Finset (Fin 11), K.card ≤ 3 → 4 ≤ (missed K).card := by
  decide +kernel

private theorem subsetOfRemoved {K : Finset (Fin 11)} {D : Finset (Sym2 (Fin 11))}
    (cover : (G.deleteEdges ↑D).IsVertexCover ↑K) : missed K ⊆ D := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨pair, hx, hy⟩ := Finset.mem_filter.mp hp
  by_contra h
  have adj : (G.deleteEdges ↑D).Adj p.1 p.2 :=
    SimpleGraph.deleteEdges_adj.mpr ⟨listed p (List.mem_toFinset.mp pair),h⟩
  exact (cover adj).elim hx hy

private theorem minimumExists (H : SimpleGraph (Fin 11)) : ∃ K, IsMinCover H K := by
  classical
  have ex : ∃ k : ℕ, ∃ K : Finset (Fin 11), H.IsVertexCover ↑K ∧ K.card = k := by
    refine ⟨_,Finset.univ,?_,rfl⟩
    intro x y _
    exact Or.inl (Finset.mem_univ x)
  obtain ⟨K,hK,number⟩ := Nat.find_spec ex
  exact ⟨K,hK,fun Q hQ => number.le.trans (Nat.find_min' ex ⟨Q,hQ,rfl⟩)⟩

theorem three (C : Circuit) (small : C.size ≤ 21) (least : IsLeastAO G C)
    (top : TopForm G C) (junk2 : 2 ≤ dirty C) {t : ℕ} (t2 : t ≤ 2)
    (balance : charge C = (U C).card + t) (tight : charge C < 2 * (U C).card)
    (u3 : (U C).card = 3) :
    dirty C = 2 ∧ 4 ≤ centered C ∧ 1 ≤ t ∧
      ∀ g h, junk G C = {g,h} → ¬InCone 11 C g h := by
  have ledger := (PEqualNP.Outside.L_meta_17747 C least top)
  obtain ⟨size, caps, _⟩ := ledger
  change 16 + centered C + 2 * emptyT C + dirty C + extra C ≤ C.size + (U C).card + 1 at size
  obtain ⟨K,hK⟩ := minimumExists (G.deleteEdges ↑(U C))
  have km : K.card ≤ centered C := caps K hK
  have mc := Finset.card_le_card (subsetOfRemoved hK.1)
  have low : 4 ≤ centered C := by
    by_contra! h
    have hk : K.card ≤ 3 := by omega
    have := smallCoverMisses K hk
    omega
  have j2 : dirty C = 2 := by
    by_contra! bad
    have j3 : 3 ≤ dirty C := by omega
    have contradiction := PEqualNP.Outside.L_meta_5857_aux.Critical5857.threeResidualSize C least top
      (show 15 + centered C + 2 * emptyT C + dirty C + extra C ≤ C.size + (U C).card by omega)
      u3 low j3
    omega
  obtain ⟨_,_,_,positive,twice⟩ := facts C small least top junk2 t balance tight
  have t1 : 1 ≤ t := by
    by_cases h : emptyT C = 0
    · have := twice h
      unfold charge at balance
      omega
    · unfold charge at balance
      omega
  refine ⟨j2,low,t1,?_⟩
  intro g h pair cone
  have bound := PEqualNP.Outside.L_meta_17253 G C rfl least top (by omega) ⟨g,h,pair,cone⟩ u3
  change 4 ≤ 2 * emptyT C + extra C at bound
  unfold charge at balance
  omega

theorem commonTop (C : Circuit) (small : C.size ≤ 21) (least : IsLeastAO G C)
    (top : TopForm G C) (junk2 : 2 ≤ dirty C) {t : ℕ} (t2 : t ≤ 2)
    (balance : charge C = (U C).card + t) (tight : charge C < 2 * (U C).card)
    (u3 : (U C).card = 3) :
    ∃ g h : ℕ, g < h ∧ junk G C = {g,h} ∧ ¬InCone 11 C g h ∧ ¬InCone 11 C h g ∧
      ∃ a ∈ tops G C, InCone 11 C g a ∧ InCone 11 C h a := by
  classical
  obtain ⟨count,_,_,separate⟩ := three C small least top junk2 t2 balance tight u3
  have sorted : ∃ g h : ℕ, g < h ∧ junk G C = {g,h} := by
    obtain ⟨g,h,ne,p⟩ := Finset.card_eq_two.mp count
    rcases lt_or_gt_of_ne ne with f|f
    · exact ⟨g,h,f,p⟩
    · exact ⟨h,g,f,p.trans (Finset.pair_comm _ _)⟩
  obtain ⟨g,h,lt,pair⟩ := sorted
  have gh := separate g h pair
  have hg := separate h g (pair.trans (Finset.pair_comm _ _))
  refine ⟨g,h,lt,pair,gh,hg,?_⟩
  by_contra! missing
  have four : NoFourCycle G := PEqualNP.Outside.L_meta_17747.Tail.four11
  have nonempty : G.edgeFinset.Nonempty := Finset.card_pos.mp (by
    rw [PEqualNP.Outside.L_meta_17747.Tail.card11]; decide)
  have ⟨shape, route⟩ := PEqualNP.Outside.L_meta_1490 11 G C four nonempty least top
  have ledger := PEqualNP.Outside.L_meta_17747 C least top
  obtain ⟨size, covers, _⟩ := ledger
  change 16 + centered C + 2 * emptyT C + dirty C + extra C ≤ C.size + (U C).card + 1 at size
  apply (Nat.not_le_of_lt (show C.size < 22 by omega))
  apply PEqualNP.Outside.L_meta_2264 G C g h rfl least top
  · intro a ha
    exact (shape a ha).2
  · intro u v he
    obtain ⟨a,ha,b,k,hk,fi,paths,fk⟩ := route u v he
    refine ⟨a,ha,b,k,?_,fi,paths,fk⟩
    simpa [pair, Finset.mem_insert, Finset.mem_singleton] using hk
  · change 17 + centered C + 2 * emptyT C + extra C ≤ C.size + (U C).card
    omega
  · exact covers
  · exact lt
  · exact pair
  · exact gh
  · exact hg
  · exact missing

end PEqualNP.Outside.L_meta_17420.CircuitBounds
