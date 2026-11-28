import PEqualNP.Outside.L_meta_4592

namespace Range12Packing
open PEqualNP.CircuitLowerBounds PEqualNP.SharedBlockCost PEqualNP.BlindGate
  PEqualNP.Outside.L_meta_4592
variable {n m h : Nat}

private def sources (atom : Fin n → Fin n) (C : Circuit) (w : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun i => wireValue C n (fun t => decide (t=atom i)) w = true)

private theorem as_union (atom : Fin n → Fin n) (C : Circuit) (ok : IsOrCircuit n C)
    (j : Fin C.size) : ∃ a b, C.gates[j.val].inputs=[a,b] ∧ a<n+j.val ∧ b<n+j.val ∧
      sources atom C (n+j.val) = sources atom C a ∪ sources atom C b := by
  obtain ⟨j,jh⟩ := j
  change j < C.gates.length at jh
  simp only [Fin.val_mk]
  obtain ⟨o,arity,back⟩ := ok j jh
  obtain ⟨a,b,ins⟩ := List.length_eq_two.mp arity
  have isOr : C.gates[j].op = .or := by
    have aux (k : GateOp) (h : isOrOp k=true) : k = .or := by cases k <;> simp_all [isOrOp]
    exact aux _ o
  have ha := back a (by simp [ins])
  have hb := back b (by simp [ins])
  refine ⟨a,b,ins,ha,hb,?_⟩
  ext i
  let xs := List.ofFn (fun t => decide (t=atom i))
  have ln : xs.length=n := by simp [xs]
  let gs := C.gates.take j
  have head (r : Nat) (lt : r<n+j) :
      (run C.gates xs).getD r false = (run gs xs).getD r false := by
    conv_lhs => rw [←List.take_append_drop j C.gates,run_append]
    apply run_getD
    have range : j≤C.gates.length := jh.le
    simpa [gs,run_length,ln,List.length_take,Nat.min_eq_left range] using lt
  have eval := run_gate C.gates xs j jh
  rw [ln,isOr,ins] at eval
  simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,Bool.or_false,id_eq] at eval
  simp only [sources,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  change (run C.gates xs).getD (n+j) false = true ↔
    (run C.gates xs).getD a false = true ∨ (run C.gates xs).getD b false = true
  rw [eval,head a ha,head b hb,Bool.or_eq_true]

private theorem pick_min {A : Finset (Fin n)} {x : Fin n} (mem : x ∈ A) (d : Fin n) :
    pick A d ≤ x := by
  have ne : A.Nonempty := ⟨_,mem⟩
  simpa [pick,ne] using Finset.min'_le A x mem

private theorem split_order (A B : Finset (Fin n)) (x d : Fin n)
    (hit : x ∈ A ∪ B) (ne : x ≠ pick (A∪B) d) :
    (x ∈ A ∧ x ≠ pick A d) ∨ (x ∈ B ∧ x ≠ pick B d) ∨ x = max (pick A d) (pick B d) := by
  by_cases ha : x ∈ A ∧ x ≠ pick A d
  · exact Or.inl ha
  by_cases hb : x ∈ B ∧ x ≠ pick B d
  · exact Or.inr (Or.inl hb)
  right; right
  have rp := pick_mem ⟨_,hit⟩ d
  have lt : pick (A∪B) d < x := lt_of_le_of_ne (pick_min hit d) ne.symm
  rcases Finset.mem_union.mp hit with hx|hx
  · have e : x = pick A d := by by_contra h; exact ha ⟨hx,h⟩
    rcases Finset.mem_union.mp rp with q|q
    · have impossible := pick_min q d; omega
    · have low := pick_min q d; rw [max_eq_left (by omega)]; exact e
  · have e : x = pick B d := by by_contra h; exact hb ⟨hx,h⟩
    rcases Finset.mem_union.mp rp with q|q
    · have low := pick_min q d; rw [max_eq_right (by omega)]; exact e
    · have impossible := pick_min q d; omega

private noncomputable def big (atom : Fin n → Fin n) (C : Circuit) (d : Fin n) (j : Fin C.size) :=
  let ins:=C.gates[j.val].inputs
  max (pick (sources atom C (ins.getD 0 0)) d) (pick (sources atom C (ins.getD 1 0)) d)

private noncomputable def small (atom : Fin n → Fin n) (C : Circuit) (d : Fin n) (j : Fin C.size) :=
  pick (sources atom C (n+j.val)) d

private theorem witness (atom : Fin n → Fin n) (inj : Function.Injective atom) (d : Fin n)
    (C : Circuit) (ok : IsOrCircuit n C) :
    ∀ w < n+C.size, ∀ x ∈ sources atom C w, x ≠ pick (sources atom C w) d →
      ∃ j : Fin C.size, big atom C d j=x ∧ small atom C d j < x ∧ small atom C d j ∈ sources atom C w := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro bound x hx ne
    by_cases input : w<n
    · have unique (i : Fin n) (mem : i ∈ sources atom C w) : atom i = ⟨w,input⟩ := by
        have hi := (Finset.mem_filter.mp mem).2
        change (run C.gates (List.ofFn (fun t => decide (t=atom i)))).getD w false = true at hi
        rw [run_getD _ _ _ (by simpa using input)] at hi
        simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem, input,eq_comm] using hi
      have rep := pick_mem ⟨_,hx⟩ d
      exact (ne (inj ((unique x hx).trans (unique _ rep).symm))).elim
    · let j : Fin C.size := ⟨w-n,by omega⟩
      have eq : n+j.val=w := by dsimp [j]; omega
      obtain ⟨a,b,ins,va,vb,un⟩ := as_union atom C ok j
      rw [eq] at un va vb
      rcases split_order _ _ x d (un ▸ hx) (un ▸ ne) with ⟨ha,da⟩|⟨hb,db⟩|top
      · obtain ⟨g,matchR,low,sub⟩ := ih a va (by omega) x ha da
        exact ⟨g,matchR,low,un ▸ Finset.mem_union_left _ sub⟩
      · obtain ⟨g,matchR,low,sub⟩ := ih b vb (by omega) x hb db
        exact ⟨g,matchR,low,un ▸ Finset.mem_union_right _ sub⟩
      · refine ⟨j,by simpa [big,ins] using top.symm,?_,?_⟩
        · simp only [small,eq]
          exact lt_of_le_of_ne (pick_min hx d) ne.symm
        · simp only [small,eq]; exact pick_mem ⟨_,hx⟩ d

theorem packer (S : Fin m → Finset (Fin n)) (atom : Fin n → Fin n) (inj : Function.Injective atom)
    (d : Fin n) (rank : Fin h → Fin n) (arm : Fin h → Fin m)
    (present : ∀ i, atom (rank i) ∈ S (arm i))
    (prior : ∀ i, ∃ k<rank i, atom k ∈ S (arm i))
    (distinct : ∀ i j, rank i=rank j → ∀ k<rank i, atom k ∈ S (arm i) → atom k ∈ S (arm j) → i=j)
    (c : Nat) (cost : HasOrCost n (Finset.univ.image S) c) : h≤c := by
  classical
  obtain ⟨C,⟨ok,outs⟩,cap⟩ := cost
  have located (i : Fin h) : ∃ j : Fin C.size, big atom C d j = rank i ∧
      small atom C d j < rank i ∧ atom (small atom C d j) ∈ S (arm i) := by
    obtain ⟨w,valid,rep⟩ := outs _ (Finset.mem_image.mpr ⟨arm i,Finset.mem_univ _,rfl⟩)
    have equiv (x : Fin n) : x ∈ sources atom C w ↔ atom x ∈ S (arm i) := by
      simp [sources,rep.2]
    have mem := (equiv _).mpr (present i)
    obtain ⟨b,low,hb⟩ := prior i
    have rb := pick_min ((equiv _).mpr hb) d
    obtain ⟨g,bi,sm,inside⟩ := witness atom inj d C ok w valid (rank i) mem (by omega)
    exact ⟨g,bi,sm,(equiv _).mp inside⟩
  choose g bigEq lower member using located
  have one : Function.Injective g := by
    intro i j eq
    apply distinct i j ((bigEq i).symm.trans (eq ▸ bigEq j)) _ (lower i) (member i)
    exact eq ▸ member j
  exact (by simpa using Fintype.card_le_of_injective g one : h≤C.size).trans cap
end Range12Packing
