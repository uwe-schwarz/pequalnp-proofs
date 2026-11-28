import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18541.Pencil

abbrev V := Fin 13

def lines (p : V) : Finset V := Finset.univ.filter (fun l => l ≠ 0 ∧ p ∈ PEqualNP.HeptadCover.singerLines3 l)
def grows (v : V) (S : Finset V) : Prop := v ∈ S ∧ ∃ a ∈ S, a < v
instance (v : V) (S : Finset V) : Decidable (grows v S) := by unfold grows; infer_instance

def demand := (Finset.univ : Finset (V × V)).filter (fun q => grows q.2 (lines q.1))
lemma demand_count : demand.card = 35 := by decide +kernel

lemma unique_point : ∀ p q l k : V, l ≠ k → l ∈ lines p → k ∈ lines p →
    l ∈ lines q → k ∈ lines q → p = q := by decide +kernel

lemma one_new (A B : Finset V) (u v : V)
    (hu : grows u (A ∪ B)) (hv : grows v (A ∪ B))
    (ua : ¬grows u A) (ub : ¬grows u B) (va : ¬grows v A) (vb : ¬grows v B) : u = v := by
  unfold grows at *
  simp only [Finset.mem_union] at *
  rcases hu with ⟨hu,w,hw,hwu⟩
  rcases hv with ⟨hv,z,hz,hzv⟩
  rcases lt_trichotomy u v with h | h | h
  · have hwv := lt_trans hwu h
    grind
  · exact h
  · have hzu := lt_trans hzv h
    grind

theorem shared_or_bound (m : ℕ) (W : ℕ → Finset V)
    (raw : ∀ i < 13, (W i).card ≤ 1)
    (gate : ∀ i, 13 ≤ i → i < 13 + m → ∃ a < i, ∃ b < i, W i = W a ∪ W b)
    (out : ∀ p, ∃ i < 13 + m, W i = lines p) : 35 ≤ m := by
  classical
  let Q := fun (e : ↥demand) (i : ℕ) => i < 13+m ∧ W i ⊆ lines e.val.1 ∧ grows e.val.2 (W i)
  have ex (e : ↥demand) : ∃ i, Q e i := by
    obtain ⟨i,hi,hw⟩ := out e.val.1
    exact ⟨i,hi,hw ▸ Finset.Subset.refl _,hw ▸ (Finset.mem_filter.mp e.property).2⟩
  let idx := fun e => Nat.find (ex e)
  have hit (e) : Q e (idx e) := Nat.find_spec (ex e)
  have fresh (e) (i) (hi : i < idx e) : ¬Q e i := Nat.find_min (ex e) hi
  have after (e) : 13 ≤ idx e := by
    by_contra! hn
    obtain ⟨_,_,hu,w,hw,hlt⟩ := hit e
    exact (ne_of_lt hlt) ((Finset.card_le_one_iff.mp (raw _ hn)) hw hu)
  let pick (e : ↥demand) : Fin m := ⟨idx e - 13, by have := (hit e).1; have := after e; omega⟩
  have inj : Function.Injective pick := by
    intro e f eq
    have indices : idx e = idx f := by
      have hh := congrArg Fin.val eq
      change idx e - 13 = idx f - 13 at hh
      have := after e
      have := after f
      omega
    obtain ⟨he,se,ue⟩ := hit e
    obtain ⟨hf,sf,uf⟩ := hit f
    rw [← indices] at hf sf uf
    obtain ⟨a,ha,b,hb,join⟩ := gate (idx e) (after e) he
    have pp : e.val.1 = f.val.1 := by
      obtain ⟨hu,w,hw,hlt⟩ := ue
      exact unique_point _ _ w _ (ne_of_lt hlt) (se hw) (se hu) (sf hw) (sf hu)
    have noneBelow (q : ↥demand) (hi : idx q = idx e) (S : ℕ) (hs : S < idx e)
        (sub : W S ⊆ W (idx e)) : ¬grows q.val.2 (W S) := by
      intro grow
      apply fresh q S (hi ▸ hs)
      have incl := (hit q).2.1
      rw [hi] at incl
      exact ⟨lt_trans hs he,sub.trans incl,grow⟩
    have sa : W a ⊆ W (idx e) := join ▸ Finset.subset_union_left
    have sb : W b ⊆ W (idx e) := join ▸ Finset.subset_union_right
    have vv := one_new (W a) (W b) _ _ (join ▸ ue) (join ▸ uf)
      (noneBelow e rfl a ha sa) (noneBelow e rfl b hb sb)
      (noneBelow f indices.symm a ha sa) (noneBelow f indices.symm b hb sb)
    exact Subtype.ext (Prod.ext pp vv)
  have bound := Fintype.card_le_of_injective _ inj
  simpa only [Fintype.card_coe, Fintype.card_fin, demand_count] using bound

end PEqualNP.Outside.L_meta_18541.Pencil
