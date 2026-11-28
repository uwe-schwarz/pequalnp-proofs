import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18683_aux

private def edgeMasks : List Nat := [513, 1025, 18, 258, 36, 1028, 72, 136, 272, 1040, 288, 544, 192, 1088, 640, 768]

theorem vertexCoverFloor : ∀ s : Fin 2048,
    (edgeMasks.all fun e => (s.val &&& e) != 0) = true → 7 ≤ ((List.range 11).filter (fun i => s.val.testBit i)).length := by
  set_option maxRecDepth 32768 in
    set_option maxHeartbeats 8000000 in decide +kernel

private def values (i : Nat) := ([2147418115, 663661903884, 34144976944, 728266375360, 21653750532, 103293914128, 26322415680, 344922804352, 414195942664, 581968119809, 1065151898146, 1097364204067, 3, 435849692940, 12, 371245215936, 192, 446461871416, 996217703737, 3088, 582520731713, 20480, 582147033861, 33024, 34288108340, 34292314996, 8736, 15, 207, 3295, 23775, 56799, 65535] : List Nat).getD i 0

theorem nearWitness : (∀ i : Fin 11, values i.val = ([2147418115, 663661903884, 34144976944, 728266375360, 21653750532, 103293914128, 26322415680, 344922804352, 414195942664, 581968119809, 1065151898146] : List Nat).getD i.val 0) ∧
    values 32 = 65535 ∧ ∀ k : Fin 22, ∃ a b : Fin (11 + k.val),
      values (11+k.val) = values a.val ||| values b.val ∨
      values (11+k.val) = values a.val &&& values b.val := by
  refine ⟨by decide, by decide, ?_⟩
  intro k
  fin_cases k
  · exact ⟨9, 10, Or.inl (by decide)⟩
  · exact ⟨0, 11, Or.inr (by decide)⟩
  · exact ⟨4, 8, Or.inl (by decide)⟩
  · exact ⟨1, 13, Or.inr (by decide)⟩
  · exact ⟨6, 7, Or.inl (by decide)⟩
  · exact ⟨3, 15, Or.inr (by decide)⟩
  · exact ⟨2, 8, Or.inl (by decide)⟩
  · exact ⟨17, 9, Or.inl (by decide)⟩
  · exact ⟨5, 18, Or.inr (by decide)⟩
  · exact ⟨6, 9, Or.inl (by decide)⟩
  · exact ⟨7, 20, Or.inr (by decide)⟩
  · exact ⟨4, 9, Or.inl (by decide)⟩
  · exact ⟨8, 22, Or.inr (by decide)⟩
  · exact ⟨2, 4, Or.inl (by decide)⟩
  · exact ⟨24, 6, Or.inl (by decide)⟩
  · exact ⟨10, 25, Or.inr (by decide)⟩
  · exact ⟨12, 14, Or.inl (by decide)⟩
  · exact ⟨27, 16, Or.inl (by decide)⟩
  · exact ⟨28, 19, Or.inl (by decide)⟩
  · exact ⟨29, 21, Or.inl (by decide)⟩
  · exact ⟨30, 23, Or.inl (by decide)⟩
  · exact ⟨31, 26, Or.inl (by decide)⟩

end PEqualNP.Outside.L_meta_18683_aux

namespace PEqualNP.Outside.L_meta_18683_aux
namespace Rectangles
abbrev V := Fin 11
def edges : Finset (V × V) :=
  {(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),
   (4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)}
def orderPair (a b : V) : V × V := if a ≤ b then (a,b) else (b,a)
def adj (a b : V) : Bool := decide (orderPair a b ∈ edges)
private lemma noSquare : ∀ a b : V, a ≠ b → ∀ c d : V,
    adj a c = true → adj b c = true → adj a d = true → adj b d = true → c = d := by
  decide +kernel

private lemma star (P Q : Finset V) (h : ∀ p ∈ P, ∀ q ∈ Q, adj p q = true) :
    P.card ≤ 1 ∨ Q.card ≤ 1 := by
  by_cases hp : P.card ≤ 1
  · exact Or.inl hp
  · right
    obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hp)
    rw [Finset.card_le_one_iff]
    intro c d hc hd
    exact noSquare a b ab c d (h a ha c hc) (h b hb c hc) (h a ha d hd) (h b hb d hd)

private lemma finiteCover : ∀ S : Finset V,
    (∀ e ∈ edges, e.1 ∈ S ∨ e.2 ∈ S) → 7 ≤ S.card := by
  set_option maxRecDepth 32768 in
    set_option maxHeartbeats 8000000 in decide +kernel

theorem rectangleGateFloor (k : Nat) (P Q : Fin k → Finset V)
    (nonempty : ∀ i, (P i).Nonempty ∧ (Q i).Nonempty)
    (sound : ∀ i, ∀ a ∈ P i, ∀ b ∈ Q i, adj a b = true)
    (cover : ∀ e ∈ edges, ∃ i a, a ∈ P i ∧ ∃ b ∈ Q i, orderPair a b = e) :
    22 ≤ (k-1) + ∑ i, (((P i).card-1) + ((Q i).card-1) + 1) := by
  classical
  let rect (i : Fin k) := (P i) ×ˢ (Q i)
  let image (i : Fin k) := (rect i).image (fun e => orderPair e.1 e.2)
  have allEdges : edges ⊆ Finset.univ.biUnion image := by
    intro e he
    obtain ⟨i,a,ha,b,hb,hab⟩ := cover e he
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩⟩
  have cardEdges : edges.card = 16 := by decide
  have weight : 16 ≤ ∑ i, (rect i).card := by
    rw [← cardEdges]
    exact (Finset.card_le_card allEdges).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun i _ => Finset.card_image_le)))
  have centered (i : Fin k) : ∃ c : V, ∀ a ∈ P i, ∀ b ∈ Q i, c = a ∨ c = b := by
    rcases star _ _ (sound i) with h | h
    · obtain ⟨c,hc⟩ := (nonempty i).1
      exact ⟨c,fun _ ha _ _ => Or.inl (Finset.card_le_one_iff.mp h hc ha)⟩
    · obtain ⟨c,hc⟩ := (nonempty i).2
      exact ⟨c,fun _ _ _ hb => Or.inr (Finset.card_le_one_iff.mp h hc hb)⟩
  choose center center_ok using centered
  let S := Finset.univ.image center
  have isCover : ∀ e ∈ edges, e.1 ∈ S ∨ e.2 ∈ S := by
    intro e he
    obtain ⟨i,a,ha,b,hb,h⟩ := cover e he
    have mem : center i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [←h]
    rcases center_ok i a ha b hb with eq | eq <;> rw [eq] at mem <;>
      unfold orderPair <;> split <;> simp_all
  have count : 7 ≤ k := by
    exact (finiteCover S isCover).trans (by simpa [S] using
      (Finset.card_image_le : (Finset.univ.image center).card ≤ (Finset.univ : Finset (Fin k)).card))
  have term (i : Fin k) : (rect i).card = ((P i).card-1) + ((Q i).card-1) + 1 := by
    have hp := Finset.card_pos.mpr (nonempty i).1
    have hq := Finset.card_pos.mpr (nonempty i).2
    rw [show (rect i).card = (P i).card * (Q i).card from Finset.card_product _ _]
    rcases star _ _ (sound i) with a | b
    · rw [show (P i).card = 1 by omega,one_mul]; omega
    · rw [show (Q i).card = 1 by omega,mul_one]; omega
  simp_rw [term] at weight
  omega
end Rectangles
end PEqualNP.Outside.L_meta_18683_aux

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
    · rw [ite_eq_left small] at hg
      simp [gates] at hg
    · rw [ite_eq_right small] at hroot hg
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

namespace PEqualNP.Outside.L_meta_18683_aux
namespace Rectangles
open Sharing

private theorem sharedStarReduced (k : Nat) (c : Fin k → V) (T : Fin k → Tree)
    (red : ∀ i, ∀ g ∈ gates (T i), 2 ≤ (support g).card)
    (valid : ∀ i, ∀ v ∈ support (T i), adj (c i) v = true)
    (covers : ∀ e ∈ edges, ∃ i v, v ∈ support (T i) ∧ orderPair (c i) v = e) :
    22 ≤ (Finset.univ.biUnion fun i => gates (T i)).card + k + (k-1) := by
  classical
  let label (p : V) (t : Tree) := (p,t)
  let leaves := Finset.univ.biUnion fun i => (support (T i)).image (fun v => label (c i) (.leaf v))
  let internal := Finset.univ.biUnion fun i => (gates (T i)).image (label (c i))
  let roots := Finset.univ.image (fun i => label (c i) (T i))
  let children (p : V × Tree) := (sons p.2).image (label p.1)
  have side (i : Fin k) {t : Tree} (ht : t ∈ verts (T i)) :
      label (c i) t ∈ roots ∪ internal.biUnion children := by
    rcases Finset.mem_insert.mp (endpoints _ ht) with rfl | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · obtain ⟨q,hq,hchild⟩ := Finset.mem_biUnion.mp h
      have hin : label (c i) q ∈ internal := Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨q,hq,rfl⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨label (c i) q,hin,Finset.mem_image.mpr ⟨t,hchild,rfl⟩⟩)
  have all : leaves ∪ internal ⊆ roots ∪ internal.biUnion children := by
    intro x hx
    rcases Finset.mem_union.mp hx with hl | hi
    · obtain ⟨i,_,hm⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
      exact side i (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hv,rfl⟩))
    · obtain ⟨i,_,hm⟩ := Finset.mem_biUnion.mp hi
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hm
      exact side i (Finset.mem_union_right _ hg)
  have dis : Disjoint leaves internal := by
    rw [Finset.disjoint_left]
    intro x hl hi
    obtain ⟨i,_,hm⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨j,_,hm⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨g,hg,eq⟩ := Finset.mem_image.mp hm
    have same : g = Tree.leaf v := congrArg Prod.snd eq
    exact noLeaf (T j) v (same ▸ hg)
  have hr : roots.card ≤ k := by
    simpa [roots] using (Finset.card_image_le :
      (Finset.univ.image (fun i => label (c i) (T i))).card ≤ (Finset.univ : Finset (Fin k)).card)
  have degree (p : V × Tree) : (children p).card ≤ 2 := by
    apply Finset.card_image_le.trans
    cases p.2 with
    | leaf => simp [sons]
    | branch a b => exact (Finset.card_insert_le _ _).trans (by simp)
  have hchild := (Finset.card_biUnion_le (s := internal) (t := children)).trans
    (Finset.sum_le_sum (fun i _ => degree i))
  simp at hchild
  have vertexBound := (Finset.card_le_card all).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint dis] at vertexBound
  have sizeLeaf : leaves.card ≤ k + internal.card := by omega
  have onEdges : edges ⊆ leaves.image (fun (s : V × Tree) => orderPair s.1 (first s.2)) := by
    intro e he
    obtain ⟨i,v,hv,eq⟩ := covers e he
    exact Finset.mem_image.mpr ⟨label (c i) (.leaf v),Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨v,hv,rfl⟩⟩,eq⟩
  have edgeCt : edges.card = 16 := by decide
  have firstBound := (Finset.card_le_card onEdges).trans Finset.card_image_le
  rw [edgeCt] at firstBound
  let active := Finset.univ.biUnion (fun i => gates (T i))
  have ins {p : V × Tree} (hp : p ∈ internal) :
      ∃ i, p.1 = c i ∧ p.2 ∈ gates (T i) := by
    obtain ⟨i,_,hm⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hm
    exact ⟨i,rfl,hs⟩
  have inj : internal.card ≤ active.card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨i,_,h⟩ := ins hp
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
    · intro p hp q hq eq
      obtain ⟨i,hi,gi⟩ := ins hp
      obtain ⟨j,hj,gj⟩ := ins hq
      change p.2 = q.2 at eq
      have two := red i p.2 gi
      obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1 < (support p.2).card)
      apply Prod.ext _ eq
      rw [hi,hj]
      by_contra hne
      have ai := inside gi ha
      have bi := inside gi hb
      rw [eq] at ha hb
      exact ab (noSquare _ _ hne _ _ (valid i a ai) (valid j a (inside gj ha))
        (valid i b bi) (valid j b (inside gj hb)))
  have centerHit : ∀ e ∈ edges, e.1 ∈ Finset.univ.image c ∨ e.2 ∈ Finset.univ.image c := by
    intro e he
    obtain ⟨i,v,_,rfl⟩ := covers e he
    have h : c i ∈ Finset.univ.image c := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    unfold orderPair
    split <;> simp_all
  have coverCt := (finiteCover _ centerHit).trans (Finset.card_image_le :
    (Finset.univ.image c).card ≤ (Finset.univ : Finset (Fin k)).card)
  simp only [Finset.card_univ,Fintype.card_fin] at coverCt
  change 22 ≤ active.card + k + (k-1)
  omega

theorem sharedStarGateFloor (k : Nat) (c : Fin k → V) (T : Fin k → Tree)
    (valid : ∀ i, ∀ v ∈ support (T i), adj (c i) v = true)
    (covers : ∀ e ∈ edges, ∃ i v, v ∈ support (T i) ∧ orderPair (c i) v = e) :
    22 ≤ (Finset.univ.biUnion fun i => gates (T i)).card + k + (k-1) := by
  have floor := sharedStarReduced k c (fun i => prune (T i))
    (fun i => prune_reduced (T i)) (by simpa [prune_support] using valid)
    (by simpa [prune_support] using covers)
  have sub : (Finset.univ.biUnion fun i => gates (prune (T i))) ⊆
      (Finset.univ.biUnion fun i => gates (T i)).image prune := by
    intro g hg
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp (mapped _ hi)
    exact Finset.mem_image.mpr ⟨q,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩,rfl⟩
  exact floor.trans (Nat.add_le_add_right (Nat.add_le_add_right
    ((Finset.card_le_card sub).trans Finset.card_image_le) _) _)
end Rectangles
end PEqualNP.Outside.L_meta_18683_aux

theorem PEqualNP.Outside.L_meta_18683 : (∃ (x1 : ℕ → ℕ), (∀ (x2 : Fin (11 : ℕ)), x1 ↑x2 = [(2147418115 : ℕ), (663661903884 : ℕ), (34144976944 : ℕ), (728266375360 : ℕ), (21653750532 : ℕ), (103293914128 : ℕ), (26322415680 : ℕ), (344922804352 : ℕ), (414195942664 : ℕ), (581968119809 : ℕ), (1065151898146 : ℕ)].getD ↑x2 (0 : ℕ)) ∧ (∃ (x2 : Fin (32 : ℕ)), x1 ↑x2 = (65535 : ℕ)) ∧ ∀ (x2 : Fin (21 : ℕ)), ∃ (x3 : Fin ((11 : ℕ) + ↑x2)) (x4 : Fin ((11 : ℕ) + ↑x2)), x1 ((11 : ℕ) + ↑x2) = x1 ↑x3 ||| x1 ↑x4 ∨ x1 ((11 : ℕ) + ↑x2) = x1 ↑x3 &&& x1 ↑x4) := by
  sorry
