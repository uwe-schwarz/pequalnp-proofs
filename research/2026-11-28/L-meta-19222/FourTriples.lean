import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_19222.FourTriples

abbrev Mask := Fin 16
def inputs : Finset Mask := {1,2,4,8}
def triples : Finset Mask := {7,11,13,14}
def merge (a b : Mask) : Mask := ⟨a.val ||| b.val, Nat.or_lt_two_pow (n := 4) a.isLt b.isLt⟩
def available (g : List Mask) := inputs ∪ g.toFinset

/-- A binary OR circuit represented by the support of each wire, newest gate first.
The input supports are the four singleton masks. -/
inductive Program : List Mask → Prop
  | nil : Program []
  | cons {g a b} : Program g → a ∈ available g → b ∈ available g → Program (merge a b :: g)

private theorem first_use {g : List Mask} (ok : Program g) {t : Mask}
    (ht : t ∈ g) (raw : t ∉ inputs) :
    ∃ a ∈ available g, ∃ b ∈ available g, a < t ∧ b < t ∧ merge a b = t := by
  induction ok with
  | nil => simp at ht
  | @cons g a b h ha hb ih =>
    have mono : available g ⊆ available (merge a b :: g) := by
      intro z hz
      simp only [available,Finset.mem_union,List.mem_toFinset] at hz ⊢
      exact hz.imp_right (List.mem_cons_of_mem _)
    by_cases old : t ∈ g
    · obtain ⟨u,hu,v,hv,hu',hv',eq⟩ := ih old
      exact ⟨u,mono hu,v,mono hv,hu',hv',eq⟩
    · have eq : t = merge a b := (List.mem_cons.mp ht).resolve_right old
      have absent : t ∉ available g := by simpa [available,raw] using old
      have la : a ≤ t := eq ▸ (show a ≤ merge a b from Nat.left_le_or)
      have lb : b ≤ t := eq ▸ (show b ≤ merge a b from Nat.right_le_or)
      exact ⟨a,mono ha,b,mono hb,lt_of_le_of_ne la (fun e => absent (e ▸ ha)),
        lt_of_le_of_ne lb (fun e => absent (e ▸ hb)),eq.symm⟩

private theorem one_helper (x : Mask) : ¬(∀ t ∈ triples,
    ∃ a ∈ inputs ∪ triples ∪ {x}, ∃ b ∈ inputs ∪ triples ∪ {x},
      a < t ∧ b < t ∧ merge a b = t) := by
  exact (show ∀ x : Mask, ¬(∀ t ∈ triples,
    ∃ a ∈ inputs ∪ triples ∪ {x}, ∃ b ∈ inputs ∪ triples ∪ {x},
      a < t ∧ b < t ∧ merge a b = t) from by decide +kernel) x

theorem six (g : List Mask) (ok : Program g) (out : triples ⊆ g.toFinset) : 6 ≤ g.length := by
  by_contra! small
  let rest := g.toFinset \ triples
  have card : rest.card ≤ 1 := by
    have h := Finset.card_sdiff_add_card_eq_card out
    have lb := List.toFinset_card_le g
    have ht : triples.card = 4 := by decide
    dsimp [rest]
    omega
  obtain ⟨x,hx⟩ : ∃ x : Mask, rest ⊆ {x} := by
    by_cases h : rest.Nonempty
    · obtain ⟨x,m⟩ := h
      exact ⟨x,fun y hy => Finset.mem_singleton.mpr ((Finset.card_le_one.mp card) _ hy _ m)⟩
    · exact ⟨0,by simp [Finset.not_nonempty_iff_eq_empty.mp h]⟩
  apply one_helper x
  intro t ht
  have disj : ∀ t ∈ triples, t ∉ inputs := by decide +kernel
  obtain ⟨a,ha,b,hb,la,lb,eq⟩ := first_use ok (List.mem_toFinset.mp (out ht)) (disj t ht)
  have sub : available g ⊆ inputs ∪ triples ∪ {x} := by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · by_cases m : i ∈ triples
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ m)
      · exact Finset.mem_union_right _ (hx (Finset.mem_sdiff.mpr ⟨h,m⟩))
  exact ⟨a,sub ha,b,sub hb,la,lb,eq⟩

end PEqualNP.Outside.L_meta_19222.FourTriples
