import FiniteBase

namespace G11Obstructions

def checkMask (m : Nat) : Bool :=
  let c := (verts m).card
  (c != 4 || badFour m || independentFour.contains m) &&
    (!(5 ≤ c && c ≤ 7 && independentIn m) || hasPattern (c-5) m)

def block (i : Nat) : Bool := (List.range 64).all fun j => checkMask (i*64+j)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem all_blocks : ∀ i : Fin 32, block i.val = true := by decide

theorem mask_ok (m : Fin 2048) : checkMask m.val = true := by
  let i : Fin 32 := ⟨m.val/64,by have := m.isLt; omega⟩
  have ok := List.all_eq_true.mp (all_blocks i) (m.val%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : i.val*64+m.val%64=m.val := by dsimp [i]; omega
  rwa [eq] at ok

abbrev edge (i : Fin 16) := edges.getD i.val (0,0)

set_option maxRecDepth 10000 in
theorem get_edge (i : Fin 16) : G.Adj (edge i).1 (edge i).2 := by
  revert i; decide

set_option maxRecDepth 10000 in
theorem footprints : ∀ t : Fin 3, ∀ z ∈ masks t.val, ∀ i : Fin 16, z.1.testBit i.val = true →
    z.2.testBit (edge i).1.val = true ∧ z.2.testBit (edge i).2.val = true := by decide

theorem independent_known (X : Finset (Fin 11)) (sz : X.card=4)
    (ind : ∀ u ∈ X, ∀ v ∈ X, ¬G.Adj u v) :
    ∃ a ∈ independentFour, verts a = X ∧ a < 2048 := by
  obtain ⟨m,eq⟩ := encode X
  have bad : badFour m.val = false := by
    apply Bool.eq_false_iff.mpr
    intro hb
    obtain ⟨e,mem,h⟩ := List.any_eq_true.mp hb
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
    have eu : e.1 ∈ X := eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩
    have ev : e.2 ∈ X := eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩
    exact (ind _ eu _ ev) (edges_valid e mem)
  have ok := (Bool.and_eq_true_iff.mp (mask_ok m)).1
  exact ⟨m.val,by simpa [eq,sz,bad] using ok,eq,m.isLt⟩

theorem sufficient (U : Finset (Sym2 (Fin 11))) (t : Fin 3)
    (miss : ∀ z ∈ masks t.val, ∃ i : Fin 16, z.1.testBit i.val = true ∧ s((edge i).1,(edge i).2) ∉ U)
    (X : Finset (Fin 11)) (size : X.card=t.val+5)
    (ind : ∃ A ⊆ X, A.card=4 ∧ ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v) :
    ∃ p ∈ X, ∃ l ∈ X, G.Adj p l ∧ s(p,l) ∉ U := by
  obtain ⟨m,eq⟩ := encode X
  obtain ⟨A,sub,card,sep⟩ := ind
  obtain ⟨a,mem,rep,lt⟩ := independent_known A card sep
  have nested : independentIn m.val = true := List.any_eq_true.mpr
    ⟨a,mem,beq_iff_eq.mpr (contain_bits lt (rep ▸ eq.symm ▸ sub))⟩
  have accepted := (Bool.and_eq_true_iff.mp (mask_ok m)).2
  have lo : 5≤X.card := by omega
  have hi : X.card≤7 := by have := t.isLt; omega
  have score : X.card-5=t.val := by omega
  have hit : hasPattern t.val m.val = true := by simpa [eq,nested,lo,hi,score] using accepted
  obtain ⟨z,inList,inside⟩ := List.any_eq_true.mp hit
  obtain ⟨i,en,off⟩ := miss z inList
  obtain ⟨pu,pl⟩ := footprints t z inList i en
  have inside' := beq_iff_eq.mp inside
  have p : (edge i).1 ∈ verts m.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,submask inside' _ pu⟩
  have l : (edge i).2 ∈ verts m.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _,submask inside' _ pl⟩
  exact ⟨_,eq ▸ p,_,eq ▸ l,get_edge i,off⟩

end G11Obstructions
