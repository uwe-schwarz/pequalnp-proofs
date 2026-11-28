import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_8837

abbrev Input (n : ℕ) := (Fin n → Bool) × (Fin n → Bool)

def Extends {n : ℕ} (a b : Input n) : Prop :=
  (∀ p, a.1 p = true → b.1 p = true) ∧ (∀ l, a.2 l = true → b.2 l = true)

def Upward {n : ℕ} (S : Set (Input n)) : Prop :=
  ∀ ⦃a b⦄, Extends a b → a ∈ S → b ∈ S

def single {n : ℕ} (p : Fin n) : Fin n → Bool := fun i => decide (i = p)

theorem wire_upward {n count : ℕ} (wire : ℕ → Set (Input n))
    (hp : ∀ i : Fin n, wire i = {x | x.1 i = true})
    (hl : ∀ i : Fin n, wire (n + i.val) = {x | x.2 i = true})
    (hg : ∀ k < count, ∃ a b, max a b < n+n+k ∧
      (wire (n+n+k) ∈ [wire a ∪ wire b, wire a, ∅] ∨ wire (n+n+k) = wire a ∩ wire b)) :
    ∀ w < n+n+count, Upward (wire w) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hw
    by_cases left : w < n
    · rw [hp ⟨w,left⟩]
      exact fun {_ _} ext h => ext.1 _ h
    by_cases right : w < n+n
    · let i : Fin n := ⟨w-n, by omega⟩
      have eq : w = n + i.val := by dsimp [i]; omega
      rw [eq, hl]
      exact fun {_ _} ext h => ext.2 _ h
    let k := w-(n+n)
    have eq : n+n+k = w := by dsimp [k]; omega
    obtain ⟨a,b,earlier,hg⟩ := hg k (by omega)
    rw [eq] at earlier hg
    obtain ⟨ha,hb⟩ := max_lt_iff.mp earlier
    have ua := ih a ha (by omega)
    have ub := ih b hb (by omega)
    rcases hg with h | h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h | h | h <;> rw [h]
      · exact fun {_ _} ext h => h.elim (fun h => Or.inl (ua ext h)) (fun h => Or.inr (ub ext h))
      · exact ua
      · exact fun {_ _} _ h => h.elim
    · rw [h]
      exact fun {_ _} ext h => ⟨ua ext h.1, ub ext h.2⟩

theorem singleton_incident {n : ℕ} (I : Fin n → Fin n → Prop) [DecidableRel I]
    (S : Set (Input n)) (up : Upward S)
    (sound : ∀ l : Fin n,
      (fun i => decide (¬ ∃ j, I i j ∧ single l j = true), single l) ∉ S)
    {p l : Fin n} (accepts : (single p, single l) ∈ S) : I p l := by
  by_contra hn
  apply sound l
  apply up _ accepts
  constructor
  · intro i hi
    have e : i = p := of_decide_eq_true hi
    subst i
    apply decide_eq_true
    rintro ⟨j, hij, hj⟩
    have e : j = l := of_decide_eq_true hj
    exact hn (e ▸ hij)
  · exact fun _ h => h

theorem rectangle_star {n : ℕ} (I : Fin n → Fin n → Prop)
    (uniqueLine : ∀ p r, p ≠ r → ∃! l, I p l ∧ I r l)
    (P L : Set (Fin n)) (sound : ∀ p ∈ P, ∀ l ∈ L, I p l) :
    P.Subsingleton ∨ L.Subsingleton := by
  classical
  by_cases h : P.Subsingleton
  · exact Or.inl h
  · right
    obtain ⟨p, hp, r, hr, ne⟩ := Set.not_subsingleton_iff.mp h
    obtain ⟨j, _, unique⟩ := uniqueLine p r ne
    intro a ha b hb
    exact (unique a ⟨sound p hp a ha, sound r hr a ha⟩).trans
      (unique b ⟨sound p hp b hb, sound r hr b hb⟩).symm

theorem escape_two_stars {n q : ℕ} (I : Fin n → Fin n → Prop) [DecidableRel I]
    (large : 2 < n) (degree : 2 < q + 1)
    (size : ∀ l, Fintype.card {p // I p l} = q + 1)
    (p₁ p₂ l₁ l₂ : Fin n) :
    ∃ p l, I p l ∧ p ≠ p₁ ∧ p ≠ p₂ ∧ l ≠ l₁ ∧ l ≠ l₂ := by
  classical
  have two (a b : Fin n) : ({a,b} : Finset (Fin n)).card ≤ 2 := by
    calc
      _ ≤ ({b} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  obtain ⟨l, hl, haway⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {l₁,l₂}) (t := Finset.univ) (by simpa using lt_of_le_of_lt (two l₁ l₂) large)
  have card : (Finset.univ.filter (fun p => I p l)).card = q+1 := by
    simpa only [Fintype.card_subtype] using size l
  obtain ⟨p, hp, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {p₁,p₂}) (t := Finset.univ.filter (fun p => I p l)) (by rw [card]; exact lt_of_le_of_lt (two p₁ p₂) degree)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hout haway
  exact ⟨p,l,(Finset.mem_filter.mp hp).2,hout.1,hout.2,haway.1,haway.2⟩

def Cross {n : ℕ} (S : Set (Input n)) : Prop :=
  ∃ p l : Fin n, ∀ a b : Fin n, (single a, single b) ∈ S → a = p ∨ b = l

theorem union_needs_non_cross {n q : ℕ} (I : Fin n → Fin n → Prop) [DecidableRel I]
    (large : 2 < n) (degree : 2 < q+1)
    (size : ∀ l, Fintype.card {p // I p l} = q+1)
    {A B : Set (Input n)}
    (covers : ∀ p l, I p l → (single p, single l) ∈ A ∪ B) : ¬Cross A ∨ ¬Cross B := by
  classical
  by_cases h : Cross A
  · right
    rintro ⟨p₂,l₂,h₂⟩
    obtain ⟨p₁,l₁,h₁⟩ := h
    obtain ⟨p,l,inc,hp₁,hp₂,hl₁,hl₂⟩ := escape_two_stars I large degree size p₁ p₂ l₁ l₂
    rcases covers p l inc with ha | hb
    · exact (h₁ p l ha).elim hp₁ hl₁
    · exact (h₂ p l hb).elim hp₂ hl₂
  · exact Or.inl h

theorem sound_rectangle_cross {n : ℕ} [Nonempty (Fin n)] (I : Fin n → Fin n → Prop)
    (uniqueLine : ∀ p r, p ≠ r → ∃! l, I p l ∧ I r l)
    (A B : Set (Fin n → Bool))
    (sound : ∀ p l, (single p, single l) ∈ A ×ˢ B → I p l) : Cross (A ×ˢ B) := by
  classical
  let P : Set (Fin n) := single ⁻¹' A
  let L : Set (Fin n) := single ⁻¹' B
  have center (S : Set (Fin n)) (hs : S.Subsingleton) : ∃ v, ∀ w ∈ S, w = v := by
    by_cases hn : S.Nonempty
    · obtain ⟨v,hv⟩ := hn
      exact ⟨v,fun _ hw => hs hw hv⟩
    · exact ⟨Classical.arbitrary _,fun w hw => (hn ⟨w,hw⟩).elim⟩
  rcases rectangle_star I uniqueLine P L (fun p hp l hl => sound p l ⟨hp,hl⟩) with h | h
  · obtain ⟨v,hv⟩ := center P h
    exact ⟨v,Classical.arbitrary _,fun p _ h => Or.inl (hv p h.1)⟩
  · obtain ⟨v,hv⟩ := center L h
    exact ⟨Classical.arbitrary _,v,fun _ l h => Or.inr (hv l h.2)⟩

end PEqualNP.Outside.L_meta_8837

open PEqualNP.Outside.L_meta_8837 in
theorem PEqualNP.Outside.L_meta_8837 : (∀ (x1 x2 : ℕ) (x3 : Fin x2 → Fin x2 → Prop) [x4 : DecidableRel x3],   (199 : ℕ) ≤ x1 →     x2 = x1 ^ (2 : ℕ) + x1 + (1 : ℕ) →       (∀ (x7 : Fin x2), Fintype.card { x8 : Fin x2 // x3 x8 x7 } = x1 + (1 : ℕ)) →         (∀ (x8 x9 : Fin x2), x8 ≠ x9 → ∃! x11 : Fin x2, x3 x8 x11 ∧ x3 x9 x11) →           ∀ (x9 : ℕ) (x10 : Finset ℕ) (x11 : ℕ → Set ((Fin x2 → Bool) × (Fin x2 → Bool))),             have x12 : ℕ := x2 + x2;             have x13 : ℕ := x12 + x9 - (1 : ℕ);             have x14 : Fin x2 → Fin x2 → Bool := fun (x14 x15 : Fin x2) => Decidable.decide (x15 = x14);             have x15 : ℕ → Prop := fun (x15 : ℕ) => ∀ (x16 x17 : Fin x2), x3 x16 x17 → (x14 x16, x14 x17) ∈ x11 x15;             have x16 : ℕ → Prop := fun (x16 : ℕ) => ∀ (x17 : Fin x2 → Bool), Fintype.card { x18 : Fin x2 // x17 x18 = Bool.true } ≤ x1 → (fun (x19 : Fin x2) => Decidable.decide ¬∃ (x20 : Fin x2), x3 x19 x20 ∧ x17 x20 = Bool.true, x17) ∉ x11 x16;             x12 ≤ x9 + (1 : ℕ) → x9 < x2 * (x1 / (100 : ℕ) + (1 : ℕ)) → (∀ (x19 : Fin x2), x11 ↑x19 = {x20 : (Fin x2 → Bool) × (Fin x2 → Bool) | x20.1 x19 = Bool.true} ∧ x11 (x2 + ↑x19) = {x20 : (Fin x2 → Bool) × (Fin x2 → Bool) | x20.2 x19 = Bool.true}) → (∀ x20 < x9, ∃ (x22 : ℕ) (x23 : ℕ), Max.max x22 x23 < x12 + x20 ∧ (x11 (x12 + x20) ∈ [x11 x22 ∪ x11 x23, x11 x22, ∅] ∨ x11 (x12 + x20) = x11 x22 ∩ x11 x23 ∧ (x20 ∈ x10 ∨ ∃ (x24 : Set (Fin x2 → Bool)) (x25 : Set (Fin x2 → Bool)), x11 x22 = x24 ×ˢ Set.univ ∧ x11 x23 = Set.univ ×ˢ x25))) → x15 x13 ∧ x16 x13 → (∀ x22 < x13, ¬(x15 x22 ∧ x16 x22)) → (∃ (x23 : ℕ) (x24 : ℕ), Max.max x23 x24 < x13 ∧ x11 x13 = x11 x23 ∪ x11 x24 ∧ ¬x15 x23 ∧ ¬x15 x24) → (100 : ℕ) * x10.card < x2 * x1 → x2 * (x1 + (1 : ℕ)) ≤ (100 : ℕ) * x9) := by
  intro q n I inst hq hn degree lines gates exceptional wire
  dsimp only
  intro hstart hshort inputs ops good minimal split hexc
  have large : 2 < n := by nlinarith
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a,b,earlier,output,missA,missB⟩ := split
  have up := wire_upward wire (fun i => (inputs i).1) (fun i => (inputs i).2)
    (count := gates) (fun k hk => by
      obtain ⟨x,y,lt,h | h⟩ := ops k hk
      · exact ⟨x,y,lt,Or.inl h⟩
      · exact ⟨x,y,lt,Or.inr h.1⟩)
  have complete : ∀ p l, I p l → (single p,single l) ∈ wire a ∪ wire b := by
    rw [← output]
    exact good.1
  have sound : ∀ p l, (single p,single l) ∈ wire a ∪ wire b → I p l := by
    rw [← output]
    intro p l h
    apply singleton_incident I _ (up _ (by omega)) _ h
    intro j
    apply good.2
    have card : Fintype.card {z : Fin n // single j z = true} = 1 := by
      simp [single,Fintype.card_subtype]
    omega
  have mixed : ¬ (∃ A B, wire a = A ×ˢ B) ∨ ¬ (∃ A B, wire b = A ×ˢ B) := by
    rcases union_needs_non_cross I large (by omega) degree complete with h | h
    · left
      rintro ⟨A,B,eq⟩
      apply h
      rw [eq]
      exact sound_rectangle_cross I lines A B (fun p l hm => sound p l (Or.inl (eq ▸ hm)))
    · right
      rintro ⟨A,B,eq⟩
      apply h
      rw [eq]
      exact sound_rectangle_cross I lines A B (fun p l hm => sound p l (Or.inr (eq ▸ hm)))
  sorry
