import PEqualNP.Outside.L_meta_4592

namespace Range12Packing
open PEqualNP.CircuitLowerBounds PEqualNP.SharedBlockCost PEqualNP.BlindGate PEqualNP.Outside.L_meta_4592
variable {n : Nat}

theorem certified_wire (C : Circuit) (ok : IsOrCircuit n C)
    (bind : Nat → Finset (Fin n)) (input : ∀ i : Fin n, bind i.val={i})
    (nodes : ∀ j (hj : j < C.gates.length), ∃ a b, C.gates[j].inputs = [a,b] ∧ bind (n+j)=bind a∪bind b) :
    ∀ w < n+C.size, ComputesOr n C w (bind w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro bound
    refine ⟨bound,?_⟩
    intro x
    by_cases early : w<n
    · rw [input ⟨w,early⟩]
      change (run C.gates (List.ofFn x)).getD w false = true ↔ _
      rw [run_getD _ _ _ (by simpa using early)]
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,early]
    · let j := w-n
      have hj : j<C.gates.length := by change w-n<C.size; omega
      have eq : w=n+j := by dsimp [j]; omega
      obtain ⟨a,b,ins,un⟩ := nodes j hj
      obtain ⟨valid,_,back⟩ := ok j hj
      have aux (op : GateOp) (o : isOrOp op=true) : op=.or := by cases op <;> simp_all [isOrOp]
      have op := aux _ valid
      have ha := back a (by simp [ins])
      have hb := back b (by simp [ins])
      have ia := (ih a (by omega) (by omega)).2 x
      have ib := (ih b (by omega) (by omega)).2 x
      let xs := List.ofFn x
      have len : xs.length = n := by simp [xs]
      have head (r : Nat) (ltr : r<n+j) :
          (run C.gates xs).getD r false = (run (C.gates.take j) xs).getD r false := by
        conv_lhs => rw [←List.take_append_drop j C.gates,run_append]
        apply run_getD
        simpa [run_length,len,Nat.min_eq_left hj.le] using ltr
      have ex := run_gate C.gates xs j hj
      rw [len,op,ins] at ex
      simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,Bool.or_false,id_eq] at ex
      change (run C.gates xs).getD w false = true ↔ _
      change (run C.gates xs).getD a false = true ↔ _ at ia
      change (run C.gates xs).getD b false = true ↔ _ at ib
      rw [eq,ex,←head a ha,←head b hb,Bool.or_eq_true,ia,ib,un]
      simp only [Finset.mem_union]
      grind only
end Range12Packing
