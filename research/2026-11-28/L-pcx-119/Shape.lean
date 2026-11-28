import PEqualNP.Outside.L_pcx_118

namespace PEqualNP.Outside.L_pcx_119.Structure

open PEqualNP.ProofComplexity
open PEqualNP.Outside.L_pcx_118.Bridge PEqualNP.Outside.L_pcx_118.Graph
open PEqualNP.Outside.L_pcx_118.High
open PEqualNP.Outside.L_pcx_118.Linear (V assignment formMask forms)
open PEqualNP.Outside.L_pcx_118.Finite (Row packedCert)
open PEqualNP.Outside.L_pcx_118.Strip PEqualNP.Outside.L_pcx_118.Charge

/-- At most one reachable line has two or more readers. -/
def SingleShare (P : Parents) (r : Nat) : Prop :=
  ∀ m ∈ Live P r, ∀ z ∈ Live P r, 2 ≤ InDegree P (Live P r) m →
    2 ≤ InDegree P (Live P r) z → m = z

private theorem limited_sharing {V κ : Type} [DecidableEq V] [Fintype κ]
    {F : Set (LinClause V)} {C : ClauseMap V} {P : Parents} {r c d : Nat}
    (rules : ∀ i ≤ r, Rule F C P i) (fr : ∀ a, FalseAt C a r)
    (rc : LocalEdge P r r c) (rd : LocalEdge P r r d) (ne : c ≠ d)
    (axCount : (WithArity P r 0).card = 22) (unique : SingleShare P r)
    (labels : Fintype.card κ = 22)
    (ax : κ → LinClause V) (exh : F = Set.range ax) (point : κ → (V → Bool) → Prop)
    (point_exists : ∀ k, ∃ a, point k a)
    (one : ∀ {a k}, point k a → ∀ j, (¬ LinClauseSat a (ax j)) ↔ j = k)
    (side : (V → Bool) → Bool)
    (side_choose : ∀ a, FalseAt C a (if side a then c else d))
    (force_exists : ∃ a, Forced (fun a k => ¬ LinClauseSat a (ax k)) point side a) :
    ∃ z < r,
      (∀ a, Forced (fun a k => ¬ LinClauseSat a (ax k)) point side a → FalseAt C a z) ∧
      (∀ a, FalseAt C a z → ∃ k, (¬ LinClauseSat a (ax k)) ∧ ∀ b, point k b → FalseAt C b z) ∧
      (∀ a, ¬ FalseAt C a z → ∃ k, (¬ LinClauseSat a (ax k)) ∧ ∃ b, point k b ∧ ¬ FalseAt C b z) := by
  have crit : ∀ k, ∃ a : V → Bool, ∀ j, (¬ LinClauseSat a (ax j)) ↔ j = k := by
    intro k
    obtain ⟨a, ha⟩ := point_exists k
    exact ⟨a, one ha⟩
  obtain ⟨leaf, _, atLeaf, lb, covers⟩ := unique_leaves rules fr ax exh crit
  have card := arity_count rules
  have ex : (WithArity P r 0).card = Fintype.card κ := by omega
  let E := LocalEdge P r
  let B := fun a i => i ∈ Live P r ∧ FalseAt C a i
  let bad := fun a k => ¬ LinClauseSat a (ax k)
  have branch : ∀ a, B a (if side a then c else d) := by
    intro a
    refine ⟨?_, side_choose a⟩
    cases h : side a
    · exact (live_iff rules).2 (by simpa [h] using (Relation.ReflTransGen.single rd))
    · exact (live_iff rules).2 (by simpa [h] using (Relation.ReflTransGen.single rc))
  have route : ∀ a i, B a i →
      ∃ k, bad a k ∧ Walk (fun u v => E u v ∧ B a v) i (leaf k) := by
    intro a i bi
    have ir := walk_le (bounded_edge rules) ((live_iff rules).1 bi.1)
    obtain ⟨j, j0, _, jf, w⟩ := localized_route rules a ir bi.2
    obtain ⟨wm, jm⟩ := walk_keep_live rules bi.1 w
    have jax : j ∈ WithArity P r 0 := by simpa [WithArity, j0] using jm
    obtain ⟨k, hk⟩ := covers ex j jax
    have ceq : C j = ax k := hk ▸ (atLeaf k).2
    exact ⟨k, by simpa [bad, FalseAt, ceq] using jf, hk ▸ wm⟩
  have desc : ∀ {i j}, E i j → j < i := bounded_edge rules
  obtain ⟨a, ha⟩ := force_exists
  obtain ⟨p, q, z, hp, hq, ep, eq, pq, _, common⟩ :=
    entry_exists desc rc rd ne bad point leaf B side one branch route point_exists ha
  have from_left : ∀ {p}, p = r ∨ Walk E c p → p ∈ Live P r := by
    intro p hp
    rcases hp with rfl | hp
    · exact (live_iff rules).2 .refl
    · exact (live_iff rules).2 (.head rc hp)
  have from_right : ∀ {p}, p = r ∨ Walk E d p → p ∈ Live P r := by
    intro p hp
    rcases hp with rfl | hp
    · exact (live_iff rules).2 .refl
    · exact (live_iff rules).2 (.head rd hp)
  have zl : z ∈ Live P r := live_closed rules (from_left hp) ep.2
  have zd : 2 ≤ InDegree P (Live P r) z := shared_degree (from_left hp) (from_right hq) ep.2 eq.2 pq
  have one_merge : ∀ p q m, (p = r ∨ Walk E c p) → (q = r ∨ Walk E d q) →
      E p m → E q m → p ≠ q → m = z := by
    intro p q m hp hq ep eq pq
    have ml := live_closed rules (from_left hp) ep.2
    exact unique _ ml _ zl
      (shared_degree (from_left hp) (from_right hq) ep.2 eq.2 pq) zd
  have lem := one_entry_characterization desc rc rd ne bad point leaf B side one branch route
    point_exists one_merge common
  have zr : z < r := (desc ep).trans_le ep.1
  exact ⟨z, zr, by simpa [B, zl] using lem⟩

local instance : Fintype K := Fintype.ofFinset
  (p := {x | x ∈ PEqualNP.Outside.L_pcx_118.Finite.axioms.zip PEqualNP.Outside.L_pcx_118.Finite.critical})
  ((PEqualNP.Outside.L_pcx_118.Finite.axioms.zip PEqualNP.Outside.L_pcx_118.Finite.critical).toFinset)
  (by intro x; simp)

private theorem too_few_binary (rows : List Row)
    (valid : rows.all packedCert = true)
    (ids : rows.map Prod.fst = (List.range 4095).map (1 + ·))
    {C : ClauseMap V} {P : Parents} {r c d : Nat}
    (rules : ∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i)
    (fr : ∀ a, FalseAt C a r)
    (prev : ∀ j < r, ∃ a, LinClauseSat a (C j))
    (rc : LocalEdge P r r c) (rd : LocalEdge P r r d) (ne : c ≠ d)
    (axCount : (WithArity P r 0).card = 22) (unique : SingleShare P r)
    (f : Finset V) (nf : f ≠ ∅)
    (br : ∀ a, if Odd (f.filter (fun v => a v = true)).card
      then FalseAt C a c else FalseAt C a d) : False := by
  have hq : 0 < formMask f :=
    Nat.pos_of_ne_zero (PEqualNP.Outside.L_pcx_118.Linear.mask_nz (Finset.nonempty_iff_ne_empty.mpr nf))
  have hlt := PEqualNP.Outside.L_pcx_118.Linear.mask_lt f
  obtain ⟨p,hp⟩ := PEqualNP.Outside.L_pcx_118.Finite.forced_exists rows valid ids (formMask f) hq hlt
  have bc : ∀ a, FalseAt C a (if side f a then c else d) := by
    intro a
    by_cases h : Odd (f.filter (fun v => a v = true)).card <;> simpa [side,h] using br a
  obtain ⟨z,hz,hw,hs,hn⟩ := limited_sharing rules fr rc rd ne axCount unique
    label_card ax formula_range pointA point_exists point_only (side f) bc
    ⟨assignment p,lift_force hp⟩
  have false_p : ¬ LinClauseSat (assignment p) (C z) := hw _ (lift_force hp)
  have hpz (a : Nat) : PEqualNP.Outside.L_pcx_118.Finite.possible p (forms (C z)) a = true ↔
      FalseAt C (assignment a) z := PEqualNP.Outside.L_pcx_118.Linear.possible_clause false_p a
  have hnz (a : Nat) : PEqualNP.Outside.L_pcx_118.Finite.possible p (forms (C z)) a = false ↔
      ¬ FalseAt C (assignment a) z := by
    rw [← hpz]
    cases PEqualNP.Outside.L_pcx_118.Finite.possible p (forms (C z)) a <;> simp
  refine PEqualNP.Outside.L_pcx_118.Finite.no_shared rows valid ids (formMask f) p (forms (C z)) hq hlt
    (PEqualNP.Outside.L_pcx_118.Linear.possible_nonempty false_p (prev z hz))
    (PEqualNP.Outside.L_pcx_118.Linear.forms_lt (C z))
    (fun a ha => (hpz a).2 (hw _ (lift_force ha))) ?_ ?_
  · intro a ha
    obtain ⟨k,hk,hh⟩ := hs _ ((hpz a).1 ha)
    exact ⟨k,(bad_iff a k).1 hk,fun b hb => (hpz b).2 (hh _ ⟨b,hb,rfl⟩)⟩
  · intro a ha
    obtain ⟨k,hk,b,⟨n,hn',rfl⟩,hb⟩ := hn _ ((hnz a).1 ha)
    exact ⟨k,(bad_iff a k).1 hk,n,hn',(hnz n).2 hb⟩


private theorem dedup_derivation {U : Type} [DecidableEq U] {F : Set (LinClause U)} {π}
    (h : IsLinDerivation F π) : IsLinDerivation F π.dedup := by
  induction h with
  | nil => exact .nil
  | @ax π D _ ax ih =>
    by_cases hd : D ∈ π
    · simpa [List.dedup_cons_of_mem hd] using ih
    · simpa [List.dedup_cons_of_notMem hd] using IsLinDerivation.ax ih ax
  | @res π A B D _ ha hb hr ih =>
    by_cases hd : D ∈ π
    · simpa [List.dedup_cons_of_mem hd] using ih
    · simpa [List.dedup_cons_of_notMem hd] using
        IsLinDerivation.res ih (List.mem_dedup.mpr ha) (List.mem_dedup.mpr hb) hr
  | @weak π A D _ ha hw ih =>
    by_cases hd : D ∈ π
    · simpa [List.dedup_cons_of_mem hd] using ih
    · simpa [List.dedup_cons_of_notMem hd] using
        IsLinDerivation.weak ih (List.mem_dedup.mpr ha) hw

/-- Every refutation has a reachable, duplicate-free representation with 22 axiom nodes.
Every such extracted proof uses at least 45 lines besides its weakenings. With at most
two weakenings the collision charges give a second, stronger lower bound. -/
theorem shape (π : List (LinClause Grid)) (refute : IsLinRefutation (PHP 4 3) π) :
    ∃ C P r,
      (∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i) ∧
      (∀ a, FalseAt C a r) ∧
      (Live P r).card ≤ π.length ∧
      (WithArity P r 0).card = 22 ∧
      (Live P r).card = 43 + (WithArity P r 1).card + Surplus P r ∧
      ¬ SingleShare P r ∧ 2 ≤ Surplus P r ∧
      ((WithArity P r 1).card ≤ 2 → 49 ≤ (Live P r).card) := by
  classical
  let π' := π.dedup.filter useful
  have hempty : ∅ ∈ π' := List.mem_filter.2
    ⟨List.mem_dedup.mpr refute.2, (useful_spec _).2 ⟨fun _ => false, by simp [LinClauseSat]⟩⟩
  obtain ⟨C, P, graph⟩ := build_graph (prune_taut (dedup_derivation refute.1))
  obtain ⟨r, lr, fr, prev, c, cr, d, dr, ne, introP, f, nf, br⟩ :=
    first_false graph hempty PEqualNP.Outside.L_pcx_118.Main.php_ax_sat
  have size : (Live P r).card ≤ π.length := by
    have hs : π'.length ≤ π.dedup.length := List.length_filter_le _ _
    exact (live_card_le P r).trans ((Nat.succ_le_of_lt lr).trans (hs.trans π.dedup_sublist.length_le))
  have rules : ∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i :=
    fun i h => graph.1 i (h.trans_lt lr)
  have crit : ∀ k : K, ∃ a : Grid → Bool, ∀ j, (¬ LinClauseSat a (ax j)) ↔ j = k := by
    intro k
    obtain ⟨a, ha⟩ := point_exists k
    exact ⟨a, point_only ha⟩
  obtain ⟨_, _, _, lower, _⟩ := unique_leaves rules fr ax formula_range crit
  rw [label_card] at lower
  have distinct : Set.InjOn C (↑(Finset.range π'.length) : Set Nat) := by
    apply Finset.card_image_iff.mp
    have same : (Finset.range π'.length).image C = π'.toFinset := by
      ext q
      simpa only [Finset.mem_image, Finset.mem_range, List.mem_toFinset] using (graph.2 q).symm
    rw [same, Finset.card_range, List.toFinset_card_of_nodup]
    exact π.nodup_dedup.filter _
  have leaf_range : WithArity P r 0 ⊆ Finset.range π'.length := by
    intro j hj
    exact Finset.mem_range.mpr ((walk_le (bounded_edge rules)
      ((live_iff rules).1 (Finset.mem_filter.mp hj).1)).trans_lt lr)
  have allLeaves : ((WithArity P r 0).image C) ⊆ Finset.univ.image ax := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have jle := walk_le (bounded_edge rules) ((live_iff rules).1 (Finset.mem_filter.mp hj).1)
    have hlen := (Finset.mem_filter.mp hj).2
    have hp : P j = [] := List.length_eq_zero_iff.mp hlen
    rcases rules j jle with h | ⟨a, _, h, _⟩ | ⟨a, _, b, _, h, _⟩
    · obtain ⟨k,hk⟩ := formula_range ▸ h.2
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk⟩
    · simp_all
    · simp_all
  have card_le := (Finset.card_le_card allLeaves).trans (Finset.card_image_le)
  rw [Finset.card_image_iff.mpr (distinct.mono (by exact leaf_range)), Finset.card_univ,
    label_card] at card_le
  have A := arity_count rules
  have multiple : ¬ SingleShare P r := by
    intro hu
    apply too_few_binary PEqualNP.Outside.L_pcx_118.Finite.allPivots
      PEqualNP.Outside.L_pcx_118.Finite.allPivots_checked
      PEqualNP.Outside.L_pcx_118.Finite.allPivots_ids rules fr prev
      (show LocalEdge P r r c from ⟨le_rfl,by simp [Edge,introP]⟩)
      (show LocalEdge P r r d from ⟨le_rfl,by simp [Edge,introP]⟩) ne (by omega) hu f nf br
  have extra : 2 ≤ Surplus P r := by
    by_contra! h
    exact multiple (fun _ hm _ hz sm sz => only_one_share rules (by omega) hm hz sm sz)
  refine ⟨C, P, r, rules, fr, size, by omega, by omega, multiple, extra, ?_⟩
  intro few
  let C' := fun i => strip (C i)
  have pu : ∀ D ∈ (linOfClause '' PHP 4 3), ∀ q ∈ D, q.1.card = 1 :=
    fun _ h => php_pure h
  have live : ∀ i ≤ r, ∃ a, FalseAt C a i := fun i h => encoded_useful graph (h.trans_lt lr)
  have rt : C' r = ∅ := strip_false fr
  have ss : ∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C' P i := strip_rules rules live pu
  have sf : ∀ a, FalseAt C' a r := by simp [FalseAt,rt,LinClauseSat]
  have sl : ∀ i ≤ r, ∃ a, FalseAt C' a i := by
    intro i hi
    obtain ⟨a,ha⟩ := live i hi
    exact ⟨a, fun h => ha ((strip_sat (live i hi) a).1 h)⟩
  exact low_bound_of_recover ss sf (by simp [introP]) lower
    (PEqualNP.Outside.L_pcx_118.Recovery.recover_of_few ss pu rt sl few)
    PEqualNP.Outside.L_pcx_118.Low.collision_crit

theorem short_shape (π : List (LinClause Grid)) (refute : IsLinRefutation (PHP 4 3) π)
    (small : π.length ≤ 51) :
    ∃ C P r, (∀ i ≤ r, Rule (linOfClause '' PHP 4 3) C P i) ∧ (∀ a, FalseAt C a r) ∧
      (WithArity P r 0).card = 22 ∧ (WithArity P r 1).card ≤ 6 ∧ ¬ SingleShare P r ∧ 2 ≤ Surplus P r ∧
      (π.length ≤ 48 → (WithArity P r 1).card = 3 ∧ Surplus P r = 2) := by
  obtain ⟨C,P,r,rules,fr,sz,axc,account,two,share,few⟩ := shape π refute
  refine ⟨C,P,r,rules,fr,axc,by omega,two,share,?_⟩
  intro small48
  constructor <;> omega

end PEqualNP.Outside.L_pcx_119.Structure
