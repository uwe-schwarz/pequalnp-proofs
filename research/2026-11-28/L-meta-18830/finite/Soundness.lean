import AllCutChecker
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace CrownAllCuts

def Clique (s : Finset Mask) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, p ≠ q → conflicts p q = true

def Bounded (k : Nat) (pool : List Mask) : Prop :=
  ∀ s : Finset Mask, (∀ x ∈ s, x ∈ pool) → Clique s → s.card < k

private theorem words_bound {s : Finset Mask} {ps : List Mask} (hc : Clique s)
    (hv : ∀ w ∈ ps, validPoint w = true)
    (hits : ∀ x ∈ s, ∃ w ∈ ps, hit x w = true) : s.card ≤ ps.length := by
  classical
  let f (x : Mask) := if h : x ∈ s then (hits x h).choose else 0
  have hf (x) (hx : x ∈ s) : f x ∈ ps ∧ hit x (f x) = true := by
    simpa [f, hx] using (hits x hx).choose_spec
  apply le_trans (Finset.card_le_card_of_injOn (s := s) (t := ps.toFinset) f ?_ ?_) (List.toFinset_card_le ps)
  · intro x hx
    exact List.mem_toFinset.mpr (hf x hx).1
  · intro x hx y hy eq
    by_contra h
    have good := commonWord x y (f x) (hv _ (hf x hx).1) (hf x hx).2 (eq ▸ (hf y hy).2)
    have bad := hc x hx y hy h
    simp_all

private theorem tail_sound (single : List Mask → Certificate → Bool) (k : Nat)
    (ih : ∀ pool c, single pool c = true → Bounded (k-1) pool)
    (ps : List Mask) (sz : ps.length < k) (hv : ∀ w ∈ ps, validPoint w = true)
    (bs : List (Mask × Certificate)) (pool : List Mask) :
    tailCheck single ps pool bs = true → Bounded k pool := by
  induction bs generalizing pool with
  | nil =>
    intro h s mem cl
    have hitAll : ∀ x ∈ pool, ∃ w ∈ ps, hit x w = true := by
      simpa [tailCheck, List.all_eq_true, List.any_eq_true] using h
    exact lt_of_le_of_lt (words_bound cl hv fun x hx => hitAll x (mem x hx)) sz
  | cons entry bs step =>
    rcases entry with ⟨p,c⟩
    simp only [tailCheck, Bool.and_eq_true]
    rintro ⟨left, right⟩ s mem cl
    by_cases hp : p ∈ s
    · have er := ih _ _ left (s.erase p) (by
        intro x hx
        obtain ⟨ne,memx⟩ := Finset.mem_erase.mp hx
        exact List.mem_filter.mpr ⟨mem _ memx, cl p hp x memx ne.symm⟩) (by
        intro x hx y hy ne
        exact cl _ (Finset.mem_of_mem_erase hx) _ (Finset.mem_of_mem_erase hy) ne)
      have card := Finset.card_erase_add_one hp
      omega
    · exact step _ right s (by
        intro x hx
        apply List.mem_filter.mpr
        refine ⟨mem _ hx, ?_⟩
        have ne : x ≠ p := fun h => hp (h ▸ hx)
        simpa using ne) cl

theorem verify_sound (depth k : Nat) (pool : List Mask) (c : Certificate)
    (h : verify depth k pool c = true) : Bounded k pool := by
  induction depth generalizing k pool c with
  | zero => simp [verify] at h
  | succ d ih =>
    cases c with
    | node ps bs =>
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      exact tail_sound (verify d (k-1)) k (fun xs cert h => ih _ xs cert h) ps h.1.1.2 h.1.2 bs pool h.2

end CrownAllCuts
