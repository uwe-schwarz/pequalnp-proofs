import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18683_aux.Sharing

abbrev V := Fin 11
inductive Tree where
  | leaf : V → Tree
  | branch : Tree → Tree → Tree
  deriving DecidableEq

def support : Tree → Finset V
  | .leaf a => {a}
  | .branch l r => support l ∪ support r

def gates : Tree → Finset Tree
  | .leaf _ => ∅
  | .branch l r => insert (.branch l r) (gates l ∪ gates r)

def sons : Tree → Finset Tree
  | .leaf _ => ∅
  | .branch l r => {l,r}

def verts (t : Tree) := (support t).image Tree.leaf ∪ gates t

lemma noLeaf (t : Tree) (a : V) : .leaf a ∉ gates t := by
  induction t with
  | leaf => simp [gates]
  | branch l r hl hr => simp [gates,hl,hr]

lemma inside {t s : Tree} (hs : s ∈ gates t) : support s ⊆ support t := by
  induction t with
  | leaf => simp [gates] at hs
  | branch l r hl hr =>
    simp only [gates,Finset.mem_insert,Finset.mem_union] at hs
    rcases hs with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (hl h).trans Finset.subset_union_left
    · exact (hr h).trans Finset.subset_union_right

lemma endpoints (t : Tree) : verts t ⊆ insert t ((gates t).biUnion sons) := by
  induction t with
  | leaf a => simp [verts,support,gates]
  | branch l r hl hr =>
    let t := Tree.branch l r
    have root : t ∈ gates t := by simp [t,gates]
    have side (s : Tree) (direct : s ∈ sons t) (sm : gates s ⊆ gates t)
        (ih : verts s ⊆ insert s ((gates s).biUnion sons)) :
        verts s ⊆ (gates t).biUnion sons := by
      intro j hj
      rcases Finset.mem_insert.mp (ih hj) with rfl | h
      · exact Finset.mem_biUnion.mpr ⟨t,root,direct⟩
      · obtain ⟨v,hv,hjv⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_biUnion.mpr ⟨v,sm hv,hjv⟩
    have ll := side l (by simp [t,sons]) (by intro x h; simp [t,gates,h]) hl
    have rr := side r (by simp [t,sons]) (by intro x h; simp [t,gates,h]) hr
    intro x hx
    have decomp : x = t ∨ x ∈ verts l ∨ x ∈ verts r := by
      simp only [verts,support,gates,Finset.image_union,Finset.mem_union,Finset.mem_insert] at hx ⊢
      tauto
    rcases decomp with h | h | h
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (ll h))
    · exact Finset.mem_insert.mpr (Or.inr (rr h))

-- A binary OR DAG needs at least |support| - 1 distinct internal gates.
lemma supportCost (t : Tree) : (support t).card ≤ (gates t).card + 1 := by
  have ds : Disjoint ((support t).image Tree.leaf) (gates t) := by
    rw [Finset.disjoint_left]
    intro _ h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact noLeaf t a
  have hcount : (verts t).card = (support t).card + (gates t).card := by
    rw [verts,Finset.card_union_of_disjoint ds,Finset.card_image_of_injective _ (fun _ _ h => Tree.leaf.inj h)]
  have two (s : Tree) : (sons s).card ≤ 2 := by
    cases s with
    | leaf => simp [sons]
    | branch l r =>
      exact (Finset.card_insert_le _ _).trans (by simp)
  have bound := (Finset.card_le_card (endpoints t)).trans (Finset.card_insert_le _ _)
  have bi := (Finset.card_biUnion_le (s := gates t) (t := sons)).trans
    (Finset.sum_le_sum (fun i _ => two i))
  simp at bi
  omega

theorem sharedPencils (k : Nat) (T : Fin k → Tree)
    (overlap : ∀ i j, i ≠ j → ((support (T i)) ∩ support (T j)).card ≤ 1)
    (reduced : ∀ i, ∀ g ∈ gates (T i), 2 ≤ (support g).card) :
    (∑ i, ((support (T i)).card - 1)) ≤ (Finset.univ.biUnion fun i => gates (T i)).card := by
  classical
  have dis : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun i => gates (T i)) := by
    intro i _ j _ hn
    rw [Function.onFun,Finset.disjoint_left]
    intro g hi hj
    have sub := Finset.subset_inter (inside hi) (inside hj)
    have small := (Finset.card_le_card sub).trans (overlap i j hn)
    have large := reduced i g hi
    omega
  rw [Finset.card_biUnion dis]
  exact Finset.sum_le_sum fun i _ => by have := supportCost (T i); omega

def first : Tree → V
  | .leaf a => a
  | .branch a _ => first a

lemma first_mem (t : Tree) : first t ∈ support t := by
  induction t with
  | leaf a => simp [support,first]
  | branch a b ha _ => exact Finset.mem_union_left _ ha

def prune : Tree → Tree
  | .leaf v => .leaf v
  | .branch a b =>
    if (support (.branch a b)).card ≤ 1 then .leaf (first a)
    else .branch (prune a) (prune b)

lemma prune_support (t : Tree) : support (prune t) = support t := by
  induction t with
  | leaf => rfl
  | branch a b ha hb =>
    rw [prune]
    split
    next h =>
      ext v
      rw [support,Finset.mem_singleton]
      exact ⟨fun e => e ▸ first_mem (a.branch b),
        fun hv => Finset.card_le_one_iff.mp h hv (first_mem (a.branch b))⟩
    next => simp [support,ha,hb]

lemma prune_reduced (t : Tree) : ∀ g ∈ gates (prune t), 2 ≤ (support g).card := by
  induction t with
  | leaf => simp [prune,gates]
  | branch a b ha hb =>
    rw [prune]
    split
    next => simp [gates]
    next h =>
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | k
      · simp only [support,prune_support] at h ⊢
        omega
      · rcases Finset.mem_union.mp k with ka | kb
        · exact ha _ ka
        · exact hb _ kb

lemma mapped (t : Tree) : gates (prune t) ⊆ (gates t).image prune := by
  induction t with
  | leaf => simp [prune,gates]
  | branch a b ha hb =>
    intro g hg
    have hroot : prune (.branch a b) ∈ (gates (.branch a b)).image prune :=
      Finset.mem_image.mpr ⟨a.branch b,by simp [gates],rfl⟩
    rw [prune] at hroot hg
    by_cases small : (support (a.branch b)).card ≤ 1
    · rw [if_pos small] at hg
      simp [gates] at hg
    · rw [if_neg small] at hroot hg
      rcases Finset.mem_insert.mp hg with rfl | k
      · exact hroot
      · rcases Finset.mem_union.mp k with ka | kb
        · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (ha ka)
          exact Finset.mem_image.mpr ⟨q,by simp [gates,hq],rfl⟩
        · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (hb kb)
          exact Finset.mem_image.mpr ⟨q,by simp [gates,hq],rfl⟩

theorem sharedUnionFloor (k : Nat) (T : Fin k → Tree)
    (overlap : ∀ i j, i ≠ j → ((support (T i)) ∩ support (T j)).card ≤ 1) :
    (∑ i, ((support (T i)).card - 1)) ≤ (Finset.univ.biUnion fun i => gates (T i)).card := by
  have lower := sharedPencils k (fun i => prune (T i))
    (fun i j h => by simpa [prune_support] using overlap i j h)
    (fun i => prune_reduced (T i))
  simp only [prune_support] at lower
  apply lower.trans
  apply (Finset.card_le_card (t := (Finset.univ.biUnion fun i => gates (T i)).image prune) ?_).trans Finset.card_image_le
  intro g hg
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hg
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (mapped _ hi)
  exact Finset.mem_image.mpr ⟨q,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩,rfl⟩

end PEqualNP.Outside.L_meta_18683_aux.Sharing
