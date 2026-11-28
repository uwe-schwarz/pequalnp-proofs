import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_49613.Core

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate]

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    all_goals (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    all_goals (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg
    all_goals (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (rename_i c e; cases c) <;> cases e <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem agree_except (k : ℕ) (gs : List Gate) : ∀ w w' : List Bool,
    (∀ g ∈ gs, k ∉ g.inputs) → w.length = w'.length →
    (∀ j, j ≠ k → w.getD j false = w'.getD j false) →
    ∀ j, j ≠ k → (wiresFrom gs w).getD j false = (wiresFrom gs w').getD j false := by
  induction gs with
  | nil => intro w w' _ _ h; exact h
  | cons g gs ih =>
    intro w w' hno hl h
    have hno' := hno g List.mem_cons_self
    have e : (g.inputs.map fun i => w.getD i false) = g.inputs.map fun i => w'.getD i false :=
      List.map_congr_left (fun a ha => h a (fun e => hno' (e ▸ ha)))
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
      (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg')) (by simp [hl])
    intro j hj
    by_cases hjl : j = w.length
    · rw [hjl, getD_snoc_eq, hl, getD_snoc_eq, e]
    · rw [getD_snoc_ne _ _ _ _ hjl, getD_snoc_ne _ _ _ _ (by omega)]
      exact h j hj

def isNotGate (op : GateOp) : Bool :=
  match op with
  | .not => true
  | _ => false

def opCount (test : GateOp → Bool) (gs : List Gate) : ℕ :=
  gs.countP (fun g => test g.op)

lemma simplify_same_op (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, g.op = op := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; rfl)
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; rfl)
  · simp at hg
  · simp at hg

lemma opCount_append (test : GateOp → Bool) (gs hs : List Gate) :
    opCount test (gs ++ hs) = opCount test gs + opCount test hs := by
  simp [opCount]

lemma opCount_cons (test : GateOp → Bool) (g : Gate) (gs : List Gate) :
    opCount test (g :: gs) = opCount test gs + (if test g.op then 1 else 0) := by
  by_cases h : test g.op <;> simp [opCount, h]

lemma simplify_opCount_le (test : GateOp → Bool) (op : GateOp) (m : ℕ) (ins : List Stat) :
    opCount test (simplify op m ins).1.toList ≤ (if test op then 1 else 0) := by
  cases h : (simplify op m ins).1 with
  | none => simp [opCount]
  | some g =>
    have hg : g ∈ (simplify op m ins).1 := by simp [h]
    have he := simplify_same_op op m ins g hg
    simp [h, opCount_cons, opCount, he]

lemma elim_opCount_le (test : GateOp → Bool) (n : ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate,
      opCount test (elim n gs acc).2 ≤ opCount test acc.2 + opCount test gs := by
  induction gs with
  | nil => intro acc; simp [elim, opCount]
  | cons g gs ih =>
    intro acc
    change opCount test (elim n gs (elimStep n acc g)).2 ≤ _
    apply (ih (elimStep n acc g)).trans
    simp only [elimStep, opCount_append, opCount_cons]
    have hb := simplify_opCount_le test g.op (n + acc.2.length)
       (g.inputs.map fun i => acc.1.getD i (Sum.inl false))
    omega

def nonNotCount (gs : List Gate) : ℕ :=
  gs.countP (fun g => !(isNotGate g.op))

lemma elim_nonNotCount (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) :
    nonNotCount (elim n gs acc).2 ≤ nonNotCount acc.2 + nonNotCount gs :=
  elim_opCount_le (fun op => !(isNotGate op)) n gs acc

lemma gateOp_mono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (l : List ℕ) (f1 f2 : ℕ → Bool) (hle : ∀ i ∈ l, f1 i = true → f2 i = true) :
    op.eval (l.map f1) = true → op.eval (l.map f2) = true := by
  rcases hop with rfl | rfl
  · intro h
    change (l.map f1).all id = true at h
    change (l.map f2).all id = true
    rw [List.all_eq_true] at h ⊢
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact hle i hi (h _ (List.mem_map_of_mem hi))
  · intro h
    change (l.map f1).any id = true at h
    change (l.map f2).any id = true
    rw [List.any_eq_true] at h ⊢
    obtain ⟨b, hb, hbt⟩ := h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact ⟨f2 i, List.mem_map_of_mem hi, hle i hi hbt⟩

def ncount (gs : List Gate) := opCount isNotGate gs

lemma flag_iff (g : Gate) : isNotGate g.op = true ↔ g.op = .not := by
  obtain ⟨op, ins⟩ := g
  cases op <;> simp [isNotGate]

lemma norm_op (g : Gate) : (normGate g).op = g.op := by
  obtain ⟨op, ins⟩ := g
  cases op <;> rfl

lemma norm_count (p : GateOp → Bool) (gs : List Gate) :
    opCount p (gs.map normGate) = opCount p gs := by
  unfold opCount
  rw [List.countP_map]
  exact List.countP_congr fun g _ => by simp [norm_op]

lemma count_le_one (gs : List Gate)
    (single : ∀ i j : Fin gs.length, (gs.get i).op = .not → (gs.get j).op = .not → i = j) :
    ncount gs ≤ 1 := by
  unfold ncount opCount
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have rest : ∀ i j : Fin gs.length, (gs.get i).op = .not → (gs.get j).op = .not → i = j :=
      fun i j hi hj => Fin.succ_inj.mp (single i.succ j.succ hi hj)
    by_cases hg : g.op = .not
    · have z : gs.countP (fun a => isNotGate a.op) = 0 := by
        apply List.countP_eq_zero.mpr
        intro a ha h
        obtain ⟨i, hi⟩ := List.mem_iff_get.mp ha
        have eqn := single (0 : Fin (g::gs).length) i.succ hg (hi ▸ (flag_iff a).mp h)
        exact Fin.succ_ne_zero i eqn.symm
      simp [z, (flag_iff g).mpr hg]
    · have flag : isNotGate g.op = false := Bool.eq_false_iff.mpr (fun h => hg ((flag_iff g).mp h))
      simpa [List.countP_cons,flag] using ih rest

lemma neg_unique {gs : List Gate} (one : ncount gs ≤ 1)
    {g h : Gate} (gm : g ∈ gs) (hm : h ∈ gs) (gn : g.op = .not) (hn : h.op = .not) :
    g = h := by
  let ns := gs.filter fun a => isNotGate a.op
  have len : ns.length ≤ 1 := by simpa [ns,ncount,opCount, List.countP_eq_length_filter] using one
  have x : g ∈ ns := List.mem_filter.mpr ⟨gm,(flag_iff g).mpr gn⟩
  have y : h ∈ ns := List.mem_filter.mpr ⟨hm,(flag_iff h).mpr hn⟩
  cases e : ns with
  | nil => simp [e] at x
  | cons a t =>
    have et : t = [] := List.eq_nil_of_length_eq_zero (by rw [e, List.length_cons] at len; omega)
    simpa [e, et] using (show g = a from by simpa [e,et] using x).trans
      (show h = a from by simpa [e,et] using y).symm

lemma gate_inputs_preserve (v : ℕ) (gs : List Gate)
    (shape : ∀ g ∈ gs, (g.op = .not ∧ g.inputs = [v]) ∨
      ((g.op = .and ∨ g.op = .or) ∧ v ∉ g.inputs)) :
    ∀ (lo hi : List Bool), lo.length = hi.length → v < lo.length →
      hi.getD v false = true →
      (∀ i, i ≠ v → hi.getD i false = true → lo.getD i false = true) →
      ∀ i, i ≠ v → (wiresFrom gs hi).getD i false = true → (wiresFrom gs lo).getD i false = true := by
  induction gs with
  | nil => intro lo hi _ _ _ close; exact close
  | cons g gs ih =>
    intro lo hi hl vh bit close
    let step (w : List Bool) := w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
    have low : v < hi.length := by omega
    have next : g.op.eval (g.inputs.map fun i => hi.getD i false) = true →
        g.op.eval (g.inputs.map fun i => lo.getD i false) = true := by
      rcases shape g List.mem_cons_self with ⟨op,pins⟩ | ⟨op,pins⟩
      · intro h
        rw [op, pins] at h
        change (!hi.getD v false) = true at h
        rw [bit] at h
        cases h
      · exact gateOp_mono g.op op g.inputs _ _ fun i hm => close i (fun eq => pins (eq ▸ hm))
    apply ih (fun a ha => shape a (List.mem_cons_of_mem _ ha)) (step lo) (step hi)
      (by simp [step,hl]) (by simp [step]; omega)
      (by simpa only [step, List.getD_append _ _ _ _ low] using bit)
    intro i ne
    by_cases endpos : i = hi.length
    · unfold step
      rw [endpos, getD_snoc_eq, ← hl, getD_snoc_eq]
      exact next
    · simp only [step, getD_snoc_ne _ _ _ _ endpos, getD_snoc_ne _ _ _ _ (show i ≠ lo.length by omega)]
      exact close i ne

lemma elim_count_drop (p : GateOp → Bool) (n v : ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate, (∀ g ∈ gs, NOk g) →
    v < acc.1.length → (∃ b, acc.1.getD v (Sum.inl false) = Sum.inl b) →
    (∃ g ∈ gs, p g.op = true ∧ v ∈ g.inputs) →
      opCount p (elim n gs acc).2 + 1 ≤ opCount p acc.2 + opCount p gs := by
  induction gs with
  | nil => intro acc _ _ _ r; simp at r
  | cons g gs ih =>
    intro acc ok hv constant read
    change opCount p (elim n gs (elimStep n acc g)).2 + 1 ≤ _
    have ot : ∀ h ∈ gs, NOk h := fun h hm => ok h (List.mem_cons_of_mem _ hm)
    let values := g.inputs.map fun i => acc.1.getD i (Sum.inl false)
    have stepCost : opCount p (elimStep n acc g).2 ≤ opCount p acc.2 + (if p g.op then 1 else 0) := by
      simpa only [elimStep, opCount_append, Nat.add_le_add_iff_left] using
        Nat.add_le_add_left (simplify_opCount_le p g.op (n+acc.2.length) values) (opCount p acc.2)
    by_cases chosen : p g.op = true ∧ v ∈ g.inputs
    · obtain ⟨b, hb⟩ := constant
      have empty : (simplify g.op (n+acc.2.length) values).1 = none := by
        have fits := ok g List.mem_cons_self
        apply simplify_count _ _ _ fits.1.1
        · simpa [values] using fits.1.2
        · intro h; simpa [values] using fits.2 h
        · exact ⟨b, List.mem_map.mpr ⟨v, chosen.2, hb⟩⟩
      have same : (elimStep n acc g).2 = acc.2 := by
        change acc.2 ++ (simplify g.op (n+acc.2.length) values).1.toList = _
        simp [empty]
      have h := elim_opCount_le p n gs (elimStep n acc g)
      rw [same] at h
      rw [opCount_cons, chosen.1, if_pos rfl]
      omega
    · have inTail : ∃ h ∈ gs, p h.op = true ∧ v ∈ h.inputs := by
        obtain ⟨h, hm, hp⟩ := read
        rcases List.mem_cons.mp hm with rfl | ht
        · exact (chosen hp).elim
        · exact ⟨_, ht, hp⟩
      have h := ih (elimStep n acc g) ot (by simp [elimStep]; omega) (by
        obtain ⟨b, hb⟩ := constant
        refine ⟨b, ?_⟩
        simp only [elimStep]
        rw [getD_snoc_ne _ _ _ _ (by omega)]
        exact hb) inTail
      rw [opCount_cons]
      omega

def readers (p : GateOp → Bool) (v : ℕ) (gs : List Gate) : ℕ :=
  gs.countP (fun g => decide (p g.op = true ∧ v ∈ g.inputs))

lemma elim_readers (p : GateOp → Bool) (n v : ℕ) (gs : List Gate) :
    ∀ acc : List Stat × List Gate, (∀ g ∈ gs, NOk g) →
    v < acc.1.length → (∃ b, acc.1.getD v (Sum.inl false) = Sum.inl b) →
    opCount p (elim n gs acc).2 + readers p v gs ≤ opCount p acc.2 + opCount p gs := by
  induction gs with
  | nil => intro acc _ _ _; simp [elim, readers, opCount]
  | cons g gs ih =>
    intro acc ok hv constant
    change opCount p (elim n gs (elimStep n acc g)).2 + _ ≤ _
    have ot : ∀ h ∈ gs, NOk h := fun h hm => ok h (List.mem_cons_of_mem _ hm)
    let values := g.inputs.map fun i => acc.1.getD i (Sum.inl false)
    have stepCost : opCount p (elimStep n acc g).2 ≤ opCount p acc.2 + (if p g.op then 1 else 0) := by
      simpa only [elimStep, opCount_append, Nat.add_le_add_iff_left] using
        Nat.add_le_add_left (simplify_opCount_le p g.op (n+acc.2.length) values) (opCount p acc.2)
    have recBound := ih (elimStep n acc g) ot (by simp [elimStep]; omega) (by
      obtain ⟨b, hb⟩ := constant
      refine ⟨b, ?_⟩
      simp only [elimStep]
      rw [getD_snoc_ne _ _ _ _ (by omega)]
      exact hb)
    by_cases chosen : p g.op = true ∧ v ∈ g.inputs
    · obtain ⟨b, hb⟩ := constant
      have empty : (simplify g.op (n+acc.2.length) values).1 = none := by
        have fits := ok g List.mem_cons_self
        apply simplify_count _ _ _ fits.1.1
        · simpa [values] using fits.1.2
        · intro h; simpa [values] using fits.2 h
        · exact ⟨b, List.mem_map.mpr ⟨v, chosen.2, hb⟩⟩
      have same : (elimStep n acc g).2 = acc.2 := by
        change acc.2 ++ (simplify g.op (n+acc.2.length) values).1.toList = _
        simp [empty]
      rw [same] at recBound
      simp [readers, List.countP_cons, chosen, opCount_cons, chosen.1] at recBound ⊢
      omega
    · simp [readers, List.countP_cons, chosen, opCount_cons] at recBound ⊢
      omega

def pin {n m : ℕ} (v : Fin n) (rename : Fin n → Fin m) (b : Bool)
    (y : Fin m → Bool) (i : Fin n) := if i = v then b else y (rename i)

lemma ofFnAt {n : ℕ} {α : Type} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem projectBinary {n m : ℕ} (v : Fin n) (rename : Fin n → Fin m) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C) (one : ncount C.gates ≤ 1)
    (depends : ∃ y : Fin m → Bool, C.eval (List.ofFn (pin v rename false y)) = false ∧
      C.eval (List.ofFn (pin v rename true y)) = true)
    (nonconstant : ∃ y z : Fin m → Bool,
      C.eval (List.ofFn (pin v rename false y)) ≠ C.eval (List.ofFn (pin v rename false z))) :
    ∃ D : Circuit, PEqualNP.MetaComplexity.FanInTwo D ∧ ncount D.gates ≤ ncount C.gates ∧
      nonNotCount D.gates + 1 ≤ nonNotCount C.gates ∧
      (0 < readers (fun op => !isNotGate op) v.val (C.gates.map normGate) ∧
        nonNotCount D.gates + readers (fun op => !isNotGate op) v.val (C.gates.map normGate) ≤ nonNotCount C.gates) ∧ ∀ y : Fin m → Bool,
        D.eval (List.ofFn y) = C.eval (List.ofFn (pin v rename false y)) := by
  let gs := C.gates.map normGate
  have nn : ncount gs = ncount C.gates := norm_count _ _
  have bn : nonNotCount gs = nonNotCount C.gates :=
    norm_count (fun op => !isNotGate op) C.gates
  have ok : ∀ g ∈ gs, NOk g := by
    intro g h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact normGate_nok _ (legal _ ha)
  have eval (x : List Bool) : (wiresFrom gs x).getD C.output false = C.eval x := by
    rw [show gs = C.gates.map normGate from rfl, wiresFrom_norm]
    rfl
  have output : C.output ≠ v.val := by
    intro eq
    obtain ⟨y,z,different⟩ := nonconstant
    have same (x : Fin m → Bool) : C.eval (List.ofFn (pin v rename false x)) = false := by
      rw [← eval, eq, getD_wiresFrom _ _ _ (by simp), ofFnAt]
      simp [pin]
    exact different ((same y).trans (same z).symm)
  obtain ⟨y, low, high⟩ := depends
  let lo := List.ofFn (pin v rename false y)
  let hi := List.ofFn (pin v rename true y)
  have agree (i : ℕ) (distinct : i ≠ v.val) : hi.getD i false = lo.getD i false := by
    by_cases within : i < n
    · let j : Fin n := ⟨i,within⟩
      have ne : j ≠ v := fun e => distinct (congrArg Fin.val e)
      change (List.ofFn _).getD j.val false = (List.ofFn _).getD j.val false
      rw [ofFnAt,ofFnAt]
      simp [pin,ne]
    · rw [List.getD_eq_default _ _ (by simp [hi]; omega), List.getD_eq_default _ _ (by simp [lo]; omega)]
  have highBit : hi.getD v.val false = true := by rw [ofFnAt]; simp [pin]
  have positiveReader : ∃ g ∈ gs, (!isNotGate g.op) = true ∧ v.val ∈ g.inputs := by
    by_contra none
    have noPos (g : Gate) (hg : g ∈ gs) (read : v.val ∈ g.inputs) : g.op = .not := by
      by_contra wrong
      apply none
      exact ⟨g,hg,by simpa [Bool.not_eq_true'] using (Bool.eq_false_iff.mpr (fun h => wrong ((flag_iff g).mp h))),read⟩
    by_cases exist : ∃ g ∈ gs, v.val ∈ g.inputs
    · obtain ⟨neg, hn, pinRead⟩ := exist
      have negOp := noPos neg hn pinRead
      have singlePin : neg.inputs = [v.val] := by
        have small := (ok neg hn).2 negOp
        generalize he : neg.inputs = ls at pinRead small ⊢
        cases ls with
        | nil => simp at pinRead
        | cons i t =>
          have et : t = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at small; omega)
          simp [et] at pinRead ⊢
          exact pinRead.symm
      have form (g : Gate) (hg : g ∈ gs) :
          (g.op = .not ∧ g.inputs = [v.val]) ∨ ((g.op = .and ∨ g.op = .or) ∧ v.val ∉ g.inputs) := by
        by_cases gn : g.op = .not
        · have e : g = neg := neg_unique (nn ▸ one) hg hn gn negOp
          exact Or.inl ⟨gn, e ▸ singlePin⟩
        · have hop := (ok g hg).1.1
          change g.op = .and ∨ g.op = .or ∨ g.op = .not at hop
          exact Or.inr ⟨hop.elim Or.inl (fun h => Or.inr (h.resolve_right gn)), fun r => gn (noPos g hg r)⟩
      have implication := gate_inputs_preserve v.val gs form lo hi (by simp [hi,lo])
        (by simp [lo]) highBit (fun i h pos => (agree i h) ▸ pos) C.output output
      have mismatch := implication ((eval _).trans high)
      rw [eval, low] at mismatch
      cases mismatch
    · have e := agree_except v.val gs hi lo (fun g hg read => exist ⟨g,hg,read⟩)
        (by simp [hi,lo]) agree C.output output
      rw [eval, eval, high, low] at e
      cases e
  let initial : List Stat := List.ofFn fun i : Fin n =>
    if i = v then Sum.inl false else Sum.inr (rename i).val
  have start (x : Fin m → Bool) :
      Inv m (List.ofFn x) (List.ofFn (pin v rename false x)) (initial, []) := by
    refine ⟨by simp [initial], ?_⟩
    intro i
    change (initial.getD i (Sum.inl false)).Valid m ∧
      (initial.getD i (Sum.inl false)).val (List.ofFn x) = (List.ofFn (pin v rename false x)).getD i false
    by_cases within : i < n
    · let j : Fin n := ⟨i, within⟩
      unfold initial
      rw [ofFnAt _ _ j, ofFnAt _ _ j]
      by_cases eq : j = v
      · simp [eq, Stat.Valid, Stat.val, pin]
      · simp only [eq, ↓reduceIte, Stat.Valid, Stat.val, pin]
        exact ⟨(rename j).isLt, ofFnAt _ _ _⟩
    · rw [List.getD_eq_default _ _ (by simp [initial]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
      exact ⟨trivial, rfl⟩
  let acc := elim m gs (initial, [])
  have sim (x : Fin m → Bool) : (acc.1.getD C.output (Sum.inl false)).val
      (wiresFrom acc.2 (List.ofFn x)) = C.eval (List.ofFn (pin v rename false x)) := by
    exact ((inv_elim m (List.ofFn x) (by simp) gs _ _ (fun g hg => (ok g hg).1) (start x)).2 C.output).2.trans (eval _)
  have kept : ncount acc.2 ≤ ncount C.gates := by
    rw [← nn]
    simpa [acc,ncount,opCount] using elim_opCount_le isNotGate m gs (initial, [])
  have small : nonNotCount acc.2 + 1 ≤ nonNotCount C.gates := by
    rw [← bn]
    have h := elim_count_drop (fun op => ! isNotGate op) m v.val gs (initial, []) ok
      (by simp [initial]) ⟨false, by change initial.getD v.val _ = _; unfold initial; rw [ofFnAt]; simp⟩ positiveReader
    simpa [acc,nonNotCount,opCount] using h
  have allReads : nonNotCount acc.2 + readers (fun op => !isNotGate op) v.val gs ≤ nonNotCount C.gates := by
    rw [← bn]
    have h := elim_readers (fun op => !isNotGate op) m v.val gs (initial, []) ok
      (by simp [initial]) ⟨false, by change initial.getD v.val _ = _; unfold initial; rw [ofFnAt]; simp⟩
    simpa [acc,nonNotCount,opCount] using h
  have hasRead : 0 < readers (fun op => !isNotGate op) v.val gs := by
    obtain ⟨g, hg, pos, read⟩ := positiveReader
    exact List.countP_pos_iff.mpr ⟨g,hg,by simp [pos,read]⟩
  cases hz : acc.1.getD C.output (Sum.inl false) with
  | inl b =>
    obtain ⟨x,z,e⟩ := nonconstant
    have a := sim x
    have c := sim z
    rw [hz] at a c
    exact (e (a.symm.trans c)).elim
  | inr o =>
    refine ⟨⟨acc.2,o⟩, elim_ok m gs _ (by simp), kept, small, ⟨hasRead,allReads⟩, ?_⟩
    intro x
    have h := sim x
    rw [hz] at h
    exact h


def five (x : Fin 5 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 2) ||
  (x 1 && x 3) || (x 1 && x 4) || (x 2 && x 3) || (x 2 && x 4) || (x 3 && x 4)


end PEqualNP.Outside.L_meta_49613.Core

namespace PEqualNP.Outside.L_meta_49613
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.L_meta_49613.Core
def target (x : Fin 8 → Bool) : Bool := (x 0 && x 3) || (x 1 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 2 && x 4) || (x 0 && x 5) || (x 1 && x 5) || (x 3 && x 5) || (x 0 && x 6) || (x 2 && x 6) || (x 3 && x 6) || (x 5 && x 6) || (x 0 && x 7) || (x 1 && x 7) || (x 3 && x 7) || (x 4 && x 7) || (x 5 && x 7) || (x 6 && x 7)

def extraVertex (k : Fin 3) : Fin 8 := ![1,2,4] k

def renumber (k : Fin 3) : Fin 8 → Fin 7 :=
  ![![0,0,5,1,6,2,3,4], ![0,5,0,1,6,2,3,4], ![0,5,6,1,0,2,3,4]] k

def trimSeven : Fin 7 → Fin 6 := ![0,1,2,3,4,5,0]
def trimSix : Fin 6 → Fin 5 := ![0,1,2,3,4,0]
def sevenPinned (k : Fin 3) (x : Fin 7 → Bool) : Bool := target (pin (extraVertex k) (renumber k) false x)
def sixPinned (k : Fin 3) (x : Fin 6 → Bool) : Bool := sevenPinned k (pin 6 trimSeven false x)

theorem readers_bound (clique : ∀ D : Circuit, FanInTwo D → ncount D.gates ≤ 1 →
    (∀ x : Fin 5 → Bool, D.eval (List.ofFn x) = five x) → 10 ≤ nonNotCount D.gates)
    (C : Circuit) (fan : FanInTwo C) (single : ncount C.gates ≤ 1)
    (ok : ∀ x : Fin 8 → Bool, C.eval (List.ofFn x) = target x) (k : Fin 3) :
    0 < readers (fun o => !isNotGate o) (extraVertex k).val (C.gates.map normGate) ∧
    12 + readers (fun o => !isNotGate o) (extraVertex k).val (C.gates.map normGate) ≤ nonNotCount C.gates := by
  have high8 : ∀ k : Fin 3, ∃ y, target (pin (extraVertex k) (renumber k) false y) = false ∧
      target (pin (extraVertex k) (renumber k) true y) = true := by decide +kernel
  obtain ⟨y8, low8, yes8⟩ := high8 k
  have var8 : ∀ k : Fin 3, sevenPinned k (fun _ => false) ≠ sevenPinned k (fun _ => true) := by decide
  obtain ⟨D, fanD, notD, _, ⟨positive, saved⟩, simD⟩ := projectBinary (extraVertex k) (renumber k) C fan single
    ⟨y8,(ok _).trans low8,(ok _).trans yes8⟩ ⟨fun _ => false, fun _ => true, by simpa only [ok, sevenPinned] using var8 k⟩
  have okD (x : Fin 7 → Bool) : D.eval (List.ofFn x) = sevenPinned k x := (simD x).trans (ok _)
  have high7 : ∀ k : Fin 3, ∃ y, sevenPinned k (pin 6 trimSeven false y) = false ∧
      sevenPinned k (pin 6 trimSeven true y) = true := by decide +kernel
  obtain ⟨y7, low7, yes7⟩ := high7 k
  have var7 : ∀ k : Fin 3, sixPinned k (fun _ => false) ≠ sixPinned k (fun _ => true) := by decide
  obtain ⟨F, fanF, notF, save7, _, simF⟩ := projectBinary 6 trimSeven D fanD (notD.trans single)
    ⟨y7,(okD _).trans low7,(okD _).trans yes7⟩ ⟨fun _ => false, fun _ => true, by simpa only [okD, sixPinned] using var7 k⟩
  have okF (x : Fin 6 → Bool) : F.eval (List.ofFn x) = sixPinned k x := (simF x).trans (okD _)
  have high6 : ∀ k : Fin 3, ∃ y, sixPinned k (pin 5 trimSix false y) = false ∧
      sixPinned k (pin 5 trimSix true y) = true := by decide +kernel
  obtain ⟨y6,low6,yes6⟩ := high6 k
  have var6 : ∀ k : Fin 3, sixPinned k (pin 5 trimSix false (fun _ => false)) ≠
      sixPinned k (pin 5 trimSix false (fun _ => true)) := by decide
  obtain ⟨G, fanG, notG, save6, _, simG⟩ := projectBinary 5 trimSix F fanF (notF.trans (notD.trans single))
    ⟨y6,(okF _).trans low6,(okF _).trans yes6⟩ ⟨fun _ => false, fun _ => true, by simpa only [okF] using var6 k⟩
  have graph : ∀ k : Fin 3, ∀ x : Fin 5 → Bool, sixPinned k (pin 5 trimSix false x) = five x := by decide +kernel
  have core := clique G fanG (notG.trans (notF.trans (notD.trans single)))
    (fun x => (simG x).trans ((okF _).trans (graph k x)))
  exact ⟨positive, by omega⟩

end PEqualNP.Outside.L_meta_49613
