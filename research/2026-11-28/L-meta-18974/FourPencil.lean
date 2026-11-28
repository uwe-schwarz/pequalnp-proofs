import PEqualNP.Defs
import PEqualNP.MetaComplexity.Helpers.ForestBound

namespace PEqualNP.Outside.L_meta_18974_geometry.FourPencil
open SimpleGraph PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def incident (p l : Fin 13) := decide (p ∈ PEqualNP.HeptadCover.singerLines3 l)
theorem selectPrivate : ∀ center l u v : Fin 13,
    incident center l = true → incident center u = false → incident center v = false →
    ∃ p : Fin 13, p ≠ center ∧ incident p l = true ∧ incident p u = false ∧ incident p v = false := by
  decide +kernel

-- The fresh-endpoint acyclicity certificate is the forest verification from L-meta-18986.
def edges {m : ℕ} (es : List (Fin m × Fin m)) : SimpleGraph (Fin m) where
  Adj a b := a ≠ b ∧ ((a,b) ∈ es ∨ (b,a) ∈ es)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

instance {m} (es : List (Fin m × Fin m)) (i j) : Decidable ((edges es).Adj i j) := by
  dsimp [edges]; infer_instance

def freshList {m : ℕ} : List (Fin m × Fin m) → Bool
  | [] => true
  | (u,v)::es => decide (u ≠ v) && es.all (fun e => decide (u ≠ e.1 ∧ u ≠ e.2)) && freshList es

theorem forest {m : ℕ} (es : List (Fin m × Fin m)) (ok : freshList es = true) :
    (edges es).IsAcyclic ∧ (edges es).edgeSet.ncard = es.length := by
  induction es with
  | nil =>
    have eq : edges ([] : List (Fin m × Fin m)) = ⊥ := by ext; simp [edges]
    rw [eq]; simp
  | cons e es ih =>
    obtain ⟨u,v⟩ := e
    simp only [freshList,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    obtain ⟨⟨ne,fresh⟩,tail⟩ := ok
    have no (j) : ¬(edges es).Adj u j := by
      rintro ⟨_,h|h⟩
      · exact (fresh _ h).1 rfl
      · exact (fresh _ h).2 rfl
    have nr : ¬(edges es).Reachable u v := by
      intro r
      obtain ⟨w,hw⟩ := r.nonempty_neighborSet_left ne
      exact no w hw
    have eq : edges ((u,v)::es) = edges es ⊔ SimpleGraph.edge u v := by
      ext i j
      simp only [edges,sup_adj,edge_adj,List.mem_cons,Prod.mk.injEq]
      tauto
    rw [eq]
    refine ⟨(ih tail).1.sup_edge_of_not_reachable nr, ?_⟩
    have count := (edges es).card_edgeFinset_sup_edge (no v) ne
    have hc (H : SimpleGraph (Fin m)) [Fintype H.edgeSet] : H.edgeFinset.card = H.edgeSet.ncard := by
      rw [←Set.ncard_coe_finset,coe_edgeFinset]
    rw [hc, hc, (ih tail).2] at count
    exact count


def arms : List (Fin 9 × Fin 9) := [(8,4),(7,3),(6,2),(5,1),(4,0),(3,0),(2,0),(1,0)]
abbrev tree := edges arms
def edgeFn (x : Fin 9 → Bool) := decide (∃ i j, tree.Adj i j ∧ x i = true ∧ x j = true)
theorem fourArms (s : Nat) (C : HasCircuitSize 9 edgeFn s) : 11 ≤ s := by
  have ac := forest arms (by decide +kernel)
  have cover : ∀ T : Finset (Fin 9), (∀ i j, tree.Adj i j → i ∈ T ∨ j ∈ T) → 4 ≤ T.card := by
    decide +kernel
  have count : tree.edgeFinset.card = 8 := by
    rw [←Set.ncard_coe_finset,coe_edgeFinset,ac.2]; rfl
  have h := PEqualNP.MetaComplexity.Helpers.Forest.forest_bound 9 4 s tree ac.1
    (by exact ⟨0,1,by decide +kernel⟩) cover C
  omega
end PEqualNP.Outside.L_meta_18974_geometry.FourPencil
