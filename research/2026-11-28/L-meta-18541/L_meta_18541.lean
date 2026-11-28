import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_18541

open PEqualNP.CircuitLowerBounds PEqualNP.HeptadCover PEqualNP.BlindGate

def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def certified (B : ℕ → Bool) : ℕ → List Gate → Prop
  | _, [] => True
  | n, g :: gs => g.inputs.all (fun i => decide (i < n)) = true ∧
      g.op.eval (g.inputs.map B) = B n ∧ certified B (n+1) gs

lemma agrees (B : ℕ → Bool) (gs : List Gate) :
    ∀ (w : List Bool), certified B w.length gs → (∀ i < w.length, w.getD i false = B i) →
    ∀ i < w.length + gs.length, (gs.foldl step w).getD i false = B i := by
  induction gs with
  | nil => intro w _ hw i h; exact hw i (by simpa using h)
  | cons g gs ih =>
    intro w hc hw i hi
    obtain ⟨back, here, more⟩ := hc
    have next : g.op.eval (g.inputs.map fun i => w.getD i false) = B w.length := by
      rw [← here]
      apply congrArg g.op.eval
      exact List.map_congr_left (fun j hj => hw j (of_decide_eq_true (List.all_eq_true.mp back j hj)))
    change (gs.foldl step (step w g)).getD i false = _
    apply ih (step w g) (by simpa [step] using more) _ i (by simp [step]; simp at hi; omega)
    intro j hj
    by_cases h : j < w.length
    · rw [step, List.getD_append _ _ _ _ h]
      exact hw j h
    · have e : j = w.length := by simp [step] at hj; omega
      subst j
      rw [step, List.getD_append_right _ _ _ _ (by omega)]
      simpa using next

def rows : List (Fin 13 × Fin 13) := [(2,1), (2,2), (2,6), (2,12), (4,1), (4,3), (4,4), (4,8), (5,2), (5,4), (5,5), (5,9), (6,3), (6,5), (6,6), (6,10), (7,4), (7,6), (7,7), (7,11), (8,5), (8,7), (8,8), (8,12), (10,1), (10,7), (10,9), (10,10), (11,2), (11,8), (11,10), (11,11), (12,3), (12,9), (12,11), (12,12)]
lemma included : ∀ p l, (p,l) ∈ rows ↔ p ∉ singerLines3 0 ∧ l ≠ 0 ∧ p ∈ singerLines3 l := by decide +kernel
def labels (p : Fin 13) : List (Fin 13) := match p.val with
  | 0 => [4, 10, 12]
  | 1 => [1, 5, 11]
  | 3 => [2, 3, 7]
  | 9 => [6, 8, 9]
  | _ => []
lemma direction : ∀ p ∈ singerLines3 0, ∀ l, l ∈ labels p ↔ l ≠ 0 ∧ p ∈ singerLines3 l := by decide +kernel
def response (x : Fin 26 → Bool) :=
  rows.any (fun e => x (Fin.castAdd 13 e.1) && x (Fin.natAdd 13 e.2))
def light (p : Fin 13) (x : Fin 26 → Bool) := (labels p).any (fun l => x (Fin.natAdd 13 l))
lemma response_true (x : Fin 26 → Bool) : response x = true ↔
    ∃ p l, p ∉ singerLines3 0 ∧ l ≠ 0 ∧ p ∈ singerLines3 l ∧
      x (Fin.castAdd 13 p) = true ∧ x (Fin.natAdd 13 l) = true := by
  simp only [response,List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨p,l⟩, h, hp, hl⟩
    obtain ⟨ho,hn,hi⟩ := (included p l).mp h
    exact ⟨p,l,ho,hn,hi,hp,hl⟩
  · rintro ⟨p,l,ho,hn,hi,hp,hl⟩
    exact ⟨(p,l),(included p l).mpr ⟨ho,hn,hi⟩,hp,hl⟩
lemma light_true (p : Fin 13) (hp : p ∈ singerLines3 0) (x : Fin 26 → Bool) :
    light p x = true ↔ ∃ l, l ≠ 0 ∧ p ∈ singerLines3 l ∧ x (Fin.natAdd 13 l) = true := by
  simp only [light,List.any_eq_true,direction p hp]
  constructor
  · rintro ⟨l,⟨ha,hb⟩,hc⟩
    exact ⟨l,ha,hb,hc⟩
  · rintro ⟨l,ha,hb,hc⟩
    exact ⟨l,⟨ha,hb⟩,hc⟩
def C : Circuit := ⟨[
  ⟨.or,[17,23]⟩,
  ⟨.or,[26,25]⟩,
  ⟨.or,[14,18]⟩,
  ⟨.or,[28,24]⟩,
  ⟨.or,[15,16]⟩,
  ⟨.or,[30,20]⟩,
  ⟨.or,[19,21]⟩,
  ⟨.or,[32,22]⟩,
  ⟨.or,[14,15]⟩,
  ⟨.or,[34,19]⟩,
  ⟨.or,[35,25]⟩,
  ⟨.and,[2,36]⟩,
  ⟨.or,[14,16]⟩,
  ⟨.or,[38,17]⟩,
  ⟨.or,[39,21]⟩,
  ⟨.and,[4,40]⟩,
  ⟨.or,[15,17]⟩,
  ⟨.or,[42,18]⟩,
  ⟨.or,[43,22]⟩,
  ⟨.and,[5,44]⟩,
  ⟨.or,[16,18]⟩,
  ⟨.or,[46,19]⟩,
  ⟨.or,[47,23]⟩,
  ⟨.and,[6,48]⟩,
  ⟨.or,[17,19]⟩,
  ⟨.or,[50,20]⟩,
  ⟨.or,[51,24]⟩,
  ⟨.and,[7,52]⟩,
  ⟨.or,[18,20]⟩,
  ⟨.or,[54,21]⟩,
  ⟨.or,[55,25]⟩,
  ⟨.and,[8,56]⟩,
  ⟨.or,[14,20]⟩,
  ⟨.or,[58,22]⟩,
  ⟨.or,[59,23]⟩,
  ⟨.and,[10,60]⟩,
  ⟨.or,[15,21]⟩,
  ⟨.or,[62,23]⟩,
  ⟨.or,[63,24]⟩,
  ⟨.and,[11,64]⟩,
  ⟨.or,[16,22]⟩,
  ⟨.or,[66,24]⟩,
  ⟨.or,[67,25]⟩,
  ⟨.and,[12,68]⟩,
  ⟨.or,[37,41]⟩,
  ⟨.or,[70,45]⟩,
  ⟨.or,[71,49]⟩,
  ⟨.or,[72,53]⟩,
  ⟨.or,[73,57]⟩,
  ⟨.or,[74,61]⟩,
  ⟨.or,[75,65]⟩,
  ⟨.or,[76,69]⟩],77⟩
def port (p : Fin 13) : ℕ := match p.val with
  | 0 => 27
  | 1 => 29
  | 3 => 31
  | 9 => 33
  | _ => 0
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
lemma semantics (x : Fin 26 → Bool) :
    C.eval (List.ofFn x) = response x ∧
    ∀ p ∈ singerLines3 0, wireValue C 26 x (port p) = light p x := by
  let y0 := GateOp.or.eval [(x 17),(x 23)]
  let y1 := GateOp.or.eval [y0,(x 25)]
  let y2 := GateOp.or.eval [(x 14),(x 18)]
  let y3 := GateOp.or.eval [y2,(x 24)]
  let y4 := GateOp.or.eval [(x 15),(x 16)]
  let y5 := GateOp.or.eval [y4,(x 20)]
  let y6 := GateOp.or.eval [(x 19),(x 21)]
  let y7 := GateOp.or.eval [y6,(x 22)]
  let y8 := GateOp.or.eval [(x 14),(x 15)]
  let y9 := GateOp.or.eval [y8,(x 19)]
  let y10 := GateOp.or.eval [y9,(x 25)]
  let y11 := GateOp.and.eval [(x 2),y10]
  let y12 := GateOp.or.eval [(x 14),(x 16)]
  let y13 := GateOp.or.eval [y12,(x 17)]
  let y14 := GateOp.or.eval [y13,(x 21)]
  let y15 := GateOp.and.eval [(x 4),y14]
  let y16 := GateOp.or.eval [(x 15),(x 17)]
  let y17 := GateOp.or.eval [y16,(x 18)]
  let y18 := GateOp.or.eval [y17,(x 22)]
  let y19 := GateOp.and.eval [(x 5),y18]
  let y20 := GateOp.or.eval [(x 16),(x 18)]
  let y21 := GateOp.or.eval [y20,(x 19)]
  let y22 := GateOp.or.eval [y21,(x 23)]
  let y23 := GateOp.and.eval [(x 6),y22]
  let y24 := GateOp.or.eval [(x 17),(x 19)]
  let y25 := GateOp.or.eval [y24,(x 20)]
  let y26 := GateOp.or.eval [y25,(x 24)]
  let y27 := GateOp.and.eval [(x 7),y26]
  let y28 := GateOp.or.eval [(x 18),(x 20)]
  let y29 := GateOp.or.eval [y28,(x 21)]
  let y30 := GateOp.or.eval [y29,(x 25)]
  let y31 := GateOp.and.eval [(x 8),y30]
  let y32 := GateOp.or.eval [(x 14),(x 20)]
  let y33 := GateOp.or.eval [y32,(x 22)]
  let y34 := GateOp.or.eval [y33,(x 23)]
  let y35 := GateOp.and.eval [(x 10),y34]
  let y36 := GateOp.or.eval [(x 15),(x 21)]
  let y37 := GateOp.or.eval [y36,(x 23)]
  let y38 := GateOp.or.eval [y37,(x 24)]
  let y39 := GateOp.and.eval [(x 11),y38]
  let y40 := GateOp.or.eval [(x 16),(x 22)]
  let y41 := GateOp.or.eval [y40,(x 24)]
  let y42 := GateOp.or.eval [y41,(x 25)]
  let y43 := GateOp.and.eval [(x 12),y42]
  let y44 := GateOp.or.eval [y11,y15]
  let y45 := GateOp.or.eval [y44,y19]
  let y46 := GateOp.or.eval [y45,y23]
  let y47 := GateOp.or.eval [y46,y27]
  let y48 := GateOp.or.eval [y47,y31]
  let y49 := GateOp.or.eval [y48,y35]
  let y50 := GateOp.or.eval [y49,y39]
  let y51 := GateOp.or.eval [y50,y43]
  let table : List Bool := [(x 0), (x 1), (x 2), (x 3), (x 4), (x 5), (x 6), (x 7), (x 8), (x 9), (x 10), (x 11), (x 12), (x 13), (x 14), (x 15), (x 16), (x 17), (x 18), (x 19), (x 20), (x 21), (x 22), (x 23), (x 24), (x 25), y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42, y43, y44, y45, y46, y47, y48, y49, y50, y51]
  let B (i : ℕ) := table.getD i false
  have c : certified B 26 C.gates := by repeat' first | apply And.intro | rfl | trivial
  have inputs : ∀ i < (List.ofFn x).length, (List.ofFn x).getD i false = B i := by
    intro i hi
    have hl : i < 26 := by simpa using hi
    interval_cases i <;> rfl
  have values := agrees B C.gates (List.ofFn x) (by simpa only [List.length_ofFn] using c) inputs
  constructor
  · change (C.gates.foldl step (List.ofFn x)).getD 77 false = _
    rw [values 77 (by simp only [List.length_ofFn]; decide)]
    change y51 = _
    simp only [response, rows, y51, y50, y49, y48, y47, y46, y45, y44, y43, y42, y41, y40, y39, y38, y37, y36, y35, y34, y33, y32, y31, y30, y29, y28, y27, y26, y25, y24, y23, y22, y21, y20, y19, y18, y17, y16, y15, y14, y13, y12, y11, y10, y9, y8, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.and_true, Bool.and_or_distrib_left, Bool.or_assoc]
    all_goals first | rfl | ac_rfl
  · intro p hp
    have split : ∀ p ∈ singerLines3 0, p = 0 ∨ p = 1 ∨ p = 3 ∨ p = 9 := by decide +kernel
    rcases split p hp with rfl | rfl | rfl | rfl
    · change (C.gates.foldl step (List.ofFn x)).getD 27 false = _
      rw [values 27 (by simp only [List.length_ofFn]; decide)]
      change y1 = ([4, 10, 12] : List (Fin 13)).any (fun l => x (Fin.natAdd 13 l))
      simp only [light, labels, y1, y0, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.and_true, Bool.or_assoc]
      all_goals first | rfl | ac_rfl
    · change (C.gates.foldl step (List.ofFn x)).getD 29 false = _
      rw [values 29 (by simp only [List.length_ofFn]; decide)]
      change y3 = ([1, 5, 11] : List (Fin 13)).any (fun l => x (Fin.natAdd 13 l))
      simp only [light, labels, y3, y2, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.and_true, Bool.or_assoc]
      all_goals first | rfl | ac_rfl
    · change (C.gates.foldl step (List.ofFn x)).getD 31 false = _
      rw [values 31 (by simp only [List.length_ofFn]; decide)]
      change y5 = ([2, 3, 7] : List (Fin 13)).any (fun l => x (Fin.natAdd 13 l))
      simp only [light, labels, y5, y4, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.and_true, Bool.or_assoc]
      all_goals first | rfl | ac_rfl
    · change (C.gates.foldl step (List.ofFn x)).getD 33 false = _
      rw [values 33 (by simp only [List.length_ofFn]; decide)]
      change y7 = ([6, 8, 9] : List (Fin 13)).any (fun l => x (Fin.natAdd 13 l))
      simp only [light, labels, y7, y6, GateOp.eval, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.and_true, Bool.or_assoc]
      all_goals first | rfl | ac_rfl

theorem near52 : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : Fin (13 : ℕ) → ℕ), x1.size ≤ (52 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 ∧ (∀ x3 ∈ x1.gates, x3.inputs.Nodup) ∧ x1.output < (26 : ℕ) + x1.size ∧ (∀ x3 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), x2 x3 < (26 : ℕ) + x1.size ∧ x2 x3 ≠ ↑x3) ∧ ∀ (x3 : Fin (26 : ℕ) → Bool), (x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (13 : ℕ)) (x5 : Fin (13 : ℕ)), x4 ∉ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x5 ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (13 : ℕ) x5) = Bool.true) ∧ ∀ x4 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), PEqualNP.BlindGate.wireValue x1 (26 : ℕ) x3 (x2 x4) = Bool.true ↔ ∃ (x6 : Fin (13 : ℕ)), x6 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x6 ∧ x3 (Fin.natAdd (13 : ℕ) x6) = Bool.true) := by
  refine ⟨C,port,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro x
  obtain ⟨hm,hs⟩ := semantics x
  exact ⟨hm ▸ response_true x,fun p hp => (hs p hp) ▸ light_true p hp x⟩

end PEqualNP.Outside.L_meta_18541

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


theorem PEqualNP.Outside.L_meta_18541 : (∃ (x1 : PEqualNP.CircuitLowerBounds.Circuit) (x2 : Fin (13 : ℕ) → ℕ), x1.size ≤ (50 : ℕ) ∧ PEqualNP.TopForm.IsAO2 (26 : ℕ) x1 ∧ (∀ x3 ∈ x1.gates, x3.inputs.Nodup) ∧ x1.output < (26 : ℕ) + x1.size ∧ (∀ x3 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), x2 x3 < (26 : ℕ) + x1.size ∧ x2 x3 ≠ ↑x3) ∧ ∀ (x3 : Fin (26 : ℕ) → Bool), (x1.eval (List.ofFn x3) = Bool.true ↔ ∃ (x4 : Fin (13 : ℕ)) (x5 : Fin (13 : ℕ)), x4 ∉ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)) ∧ x5 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x5 ∧ x3 (Fin.castAdd (13 : ℕ) x4) = Bool.true ∧ x3 (Fin.natAdd (13 : ℕ) x5) = Bool.true) ∧ ∀ x4 ∈ PEqualNP.HeptadCover.singerLines3 (0 : Fin (13 : ℕ)), PEqualNP.BlindGate.wireValue x1 (26 : ℕ) x3 (x2 x4) = Bool.true ↔ ∃ (x6 : Fin (13 : ℕ)), x6 ≠ (0 : Fin (13 : ℕ)) ∧ x4 ∈ PEqualNP.HeptadCover.singerLines3 x6 ∧ x3 (Fin.natAdd (13 : ℕ) x6) = Bool.true) := by
  sorry
