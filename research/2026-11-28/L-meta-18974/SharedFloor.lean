import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18974_geometry.Rectangle
abbrev V := Fin 13
def incident (p l : V) := decide (p ∈ PEqualNP.HeptadCover.singerLines3 l)
def edges : Finset (V × V) := Finset.univ.filter (fun e => incident e.1 e.2 = true)

private theorem noSquare : ∀ a b : V, a ≠ b → ∀ c d : V, incident a c = true →
    incident b c = true → incident a d = true → incident b d = true → c = d := by decide +kernel
private theorem star (P Q : Finset V) (ok : ∀ a ∈ P, ∀ b ∈ Q, incident a b = true) :
    P.card ≤ 1 ∨ Q.card ≤ 1 := by
  by_cases h : P.card ≤ 1
  · exact Or.inl h
  · right
    rw [Finset.card_le_one_iff]
    obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge h)
    intro x y hx hy
    exact noSquare a b ab x y (ok a ha x hx) (ok b hb x hx) (ok a ha y hy) (ok b hb y hy)


private theorem diag : ∀ v : V, incident v v = true := by decide +kernel
private theorem fiftyTwo : edges.card = 52 := by decide +kernel

-- Any nontrivial point subtotal that feeds two stars forces their line centers to coincide.
theorem pointSubtotal (S : Finset V) (h : 1 < S.card) (l m : V)
    (hl : ∀ a ∈ S, incident a l = true) (hm : ∀ a ∈ S, incident a m = true) : l = m := by
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp h
  exact noSquare a b ab l m (hl a ha) (hl b hb) (hm a ha) (hm b hb)

theorem lineSubtotal (S : Finset V) (h : 1 < S.card) (p q : V)
    (hp : ∀ a ∈ S, incident p a = true) (hq : ∀ a ∈ S, incident q a = true) : p = q := by
  by_contra pq
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp h
  exact ab (noSquare p q pq a b (hp a ha) (hq a ha) (hp b hb) (hq b hb))

-- Every rectangle cover incurs at least 64 gates when each rectangle is built as two ORs and one AND.
theorem rectangleFloor (k : Nat) (P Q : Fin k → Finset V)
    (nz : ∀ i, (P i).Nonempty ∧ (Q i).Nonempty)
    (ok : ∀ i, ∀ a ∈ P i, ∀ b ∈ Q i, incident a b = true)
    (cover : ∀ a b, incident a b = true → ∃ i, a ∈ P i ∧ b ∈ Q i) :
    64 ≤ (k-1) + ∑ i, (((P i).card-1) + ((Q i).card-1) + 1) := by
  classical
  let rect (i : Fin k) := (P i) ×ˢ (Q i)
  have all : edges ⊆ Finset.univ.biUnion rect := by
    rintro ⟨a,b⟩ he
    obtain ⟨i,ha,hb⟩ := cover a b (Finset.mem_filter.mp he).2
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_product.mpr ⟨ha,hb⟩⟩
  have count := (Finset.card_le_card all).trans (Finset.card_biUnion_le (s := Finset.univ) (t := rect))
  rw [fiftyTwo] at count
  let hit (i : Fin k) := P i ∩ Q i
  have one (i : Fin k) : (hit i).card ≤ 1 := by
    rcases star (P i) (Q i) (ok i) with h | h
    · exact (Finset.card_le_card Finset.inter_subset_left).trans h
    · exact (Finset.card_le_card Finset.inter_subset_right).trans h
  have total : (Finset.univ : Finset V) ⊆ Finset.univ.biUnion hit := by
    intro v _
    obtain ⟨i,ha,hb⟩ := cover v v (diag v)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨ha,hb⟩⟩
  have minCount := (Finset.card_le_card total).trans
    ((Finset.card_biUnion_le (s := Finset.univ) (t := hit)).trans
      (Finset.sum_le_sum (fun i _ => one i)))
  simp at minCount
  have cost (i : Fin k) : (rect i).card = ((P i).card-1) + ((Q i).card-1) + 1 := by
    have hp := Finset.card_pos.mpr (nz i).1
    have hq := Finset.card_pos.mpr (nz i).2
    rw [show (rect i).card = (P i).card * (Q i).card from Finset.card_product _ _]
    rcases star _ _ (ok i) with a | b
    · rw [show (P i).card = 1 by omega,one_mul]; omega
    · rw [show (Q i).card = 1 by omega,mul_one]; omega
  simp_rw [cost] at count
  omega

-- A gate may reuse any earlier OR wire or any raw input. A root is a star AND gate.
structure WireGate where
  lineCenter : Bool
  left : Finset V
  right : Finset V
  deriving DecidableEq
structure Root where
  lineCenter : Bool
  c : V
  leaves : Finset V
  deriving DecidableEq

private def WireGate.out (g : WireGate) := g.left ∪ g.right

def available (G : List WireGate) (d : Bool) (S : Finset V) : Prop :=
  S.card ≤ 1 ∨ ∃ g ∈ G, g.lineCenter = d ∧ g.out = S

inductive Prepared : List WireGate → Prop where
  | nil : Prepared []
  | cons (g : WireGate) {G} : Prepared G → available G g.lineCenter g.left →
    available G g.lineCenter g.right → Prepared (g :: G)

def good (r : Root) := ∀ v ∈ r.leaves,
  if r.lineCenter then incident v r.c = true else incident r.c v = true

private def edge (r : Root) (v : V) : V × V :=
  if r.lineCenter then (v,r.c) else (r.c,v)
private def pairs (r : Root) := r.leaves.image (edge r)
def covered (R : Finset Root) := R.biUnion pairs

private lemma uniqueRoot {a b : Root} (ga : good a) (gb : good b)
    (d : a.lineCenter = b.lineCenter) (s : a.leaves = b.leaves) (h : 1 < a.leaves.card) : a = b := by
  obtain ⟨d₁,c₁,S₁⟩ := a
  obtain ⟨d₂,c₂,S₂⟩ := b
  simp only at d s
  subst d₂ S₂
  have hc : c₁ = c₂ := by
    cases d₁ with
    | false => exact lineSubtotal S₁ h c₁ c₂ ga gb
    | true => exact pointSubtotal S₁ h c₁ c₂ ga gb
  subst c₂
  rfl

private lemma avail_cons {G : List WireGate} {g : WireGate} {d S}
    (h : available (g :: G) d S) :
    available G d S ∨ (g.lineCenter = d ∧ g.out = S) := by
  rcases h with h | ⟨a,ha,e⟩
  · exact Or.inl (Or.inl h)
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact Or.inr e
    · exact Or.inl (Or.inr ⟨a,ha,e⟩)

private lemma coveredBound {G : List WireGate} (prep : Prepared G) (R : Finset Root)
    (sound : ∀ r ∈ R, good r) (ready : ∀ r ∈ R, available G r.lineCenter r.leaves) :
    (covered R).card ≤ R.card + G.length := by
  classical
  induction prep generalizing R with
  | nil =>
    have est := Finset.card_biUnion_le (s := R) (t := pairs)
    have sumBound : ∑ r ∈ R, (pairs r).card ≤ ∑ _r ∈ R, 1 := by
      apply Finset.sum_le_sum
      intro r hr
      have h := ready r hr
      simp [available] at h
      exact Finset.card_image_le.trans h
    simpa [covered] using est.trans sumBound
  | @cons g G prep hgL hgR ih =>
    by_cases all : ∀ r ∈ R, available G r.lineCenter r.leaves
    · have := ih R sound all
      simp only [List.length_cons]
      omega
    push Not at all
    obtain ⟨r,hr,hn⟩ := all
    obtain ⟨hd,hs⟩ := (avail_cons (ready r hr)).resolve_left hn
    have large : 1 < r.leaves.card := by
      by_contra! z
      exact hn (Or.inl z)
    let a : Root := { r with leaves := g.left }
    let b : Root := { r with leaves := g.right }
    let E := R.erase r
    let A := insert a (insert b E)
    have parts : r.leaves = g.left ∪ g.right := hs.symm
    have sa : good a := fun v hv => sound r hr v (parts ▸ Finset.mem_union_left _ hv)
    have sb : good b := fun v hv => sound r hr v (parts ▸ Finset.mem_union_right _ hv)
    have sA : ∀ z ∈ A, good z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact sa
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact sb
      exact sound z (Finset.mem_of_mem_erase hz)
    have rA : ∀ z ∈ A, available G z.lineCenter z.leaves := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hd ▸ hgL
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hd ▸ hgR
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hz
      rcases avail_cons (ready z mem) with done | ⟨d,s⟩
      · exact done
      exact False.elim (ne ((uniqueRoot (sound r hr) (sound z mem) (hd.symm.trans d)
          (hs.symm.trans s) large).symm))
    have included : covered R ⊆ covered A := by
      intro e he
      obtain ⟨z,hz,ez⟩ := Finset.mem_biUnion.mp he
      by_cases eq : z = r
      · subst z
        obtain ⟨v,hv,ev⟩ := Finset.mem_image.mp ez
        rw [parts] at hv
        rcases Finset.mem_union.mp hv with ha | hb
        · exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_self _ _,Finset.mem_image.mpr ⟨v,ha,ev⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.mem_image.mpr ⟨v,hb,ev⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨eq,hz⟩)),ez⟩
    have cap : A.card ≤ R.card + 1 := by
      have e := Finset.card_erase_add_one hr
      have h₁ := Finset.card_insert_le a (insert b E)
      have h₂ := Finset.card_insert_le b E
      dsimp [A,E] at *
      omega
    have tot := (Finset.card_le_card included).trans (ih A sA rA)
    simp only [List.length_cons]
    omega

-- This lower bound admits arbitrary sharing of point and line OR gates before the stars.
theorem sharedStarFloor {G : List WireGate} (prep : Prepared G) (R : Finset Root)
    (sound : ∀ r ∈ R, good r) (ready : ∀ r ∈ R, available G r.lineCenter r.leaves)
    (cover : edges ⊆ covered R) :
    64 ≤ G.length + R.card + (R.card - 1) := by
  have allCount := (Finset.card_le_card cover).trans (coveredBound prep R sound ready)
  rw [fiftyTwo] at allCount
  let diags (r : Root) := ({r.c} : Finset V)
  have diagHit : (Finset.univ : Finset V) ⊆ R.biUnion diags := by
    intro v _
    have he : (v,v) ∈ edges := Finset.mem_filter.mpr ⟨Finset.mem_univ _,diag v⟩
    obtain ⟨r,hr,ha⟩ := Finset.mem_biUnion.mp (cover he)
    obtain ⟨w,_,hw⟩ := Finset.mem_image.mp ha
    have eq : r.c = v := by
      cases hd : r.lineCenter <;> simp [edge,hd] at hw <;> tauto
    exact Finset.mem_biUnion.mpr ⟨r,hr,by simp [diags,eq]⟩
  have minCount := (Finset.card_le_card diagHit).trans (Finset.card_biUnion_le (s := R) (t := diags))
  simp [diags] at minCount
  omega
end PEqualNP.Outside.L_meta_18974_geometry.Rectangle
