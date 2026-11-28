import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_119.RowParity

/-- A bit mask of the attainable three-bit syndromes. The high bit records the
parity of the number of selected cells. The other two bits record two queries. -/
abbrev Mask := Nat
abbrev State := Mask × Mask
abbrev Row := Fin 4 × Fin 4 × Fin 4

/-- First component permits the empty row, second component requires a nonempty row. -/
def row (r : Row) : State :=
  let a := r.1.val
  let b := r.2.1.val
  let c := r.2.2.val
  let labels := [4 + a, 4 + b, 4 + c, a ^^^ b, a ^^^ c, b ^^^ c, 4 + (a ^^^ b ^^^ c)]
  let m := labels.foldl (fun mask k => mask ||| (1 <<< k)) 0
  (m ||| 1, m)

def combine (a b : Mask) : Mask :=
  (List.range 8).foldl (fun acc k =>
    if (List.range 8).any (fun i => a.testBit i && b.testBit (i ^^^ k))
    then acc ||| (1 <<< k) else acc) 0

def merge (a b : State) : State := (combine a.1 b.1, combine a.2 b.2)
def layer0 : List State := [(1, 1)]
def layer1 : List State := [(17, 17), (33, 33), (51, 51), (65, 65), (85, 85), (105, 105), (129, 129), (153, 153), (165, 165), (195, 195), (255, 254)]
def layer2 : List State := [(17, 17), (33, 33), (51, 51), (65, 65), (85, 85), (105, 105), (129, 129), (153, 153), (165, 165), (195, 195), (255, 255)]
def layer3 : List State := [(17, 17), (33, 33), (51, 51), (65, 65), (85, 85), (105, 105), (129, 129), (153, 153), (165, 165), (195, 195), (255, 255)]
def layer4 : List State := [(17, 17), (33, 33), (51, 51), (65, 65), (85, 85), (105, 105), (129, 129), (153, 153), (165, 165), (195, 195), (255, 255)]
theorem all_rows (r : Row) : row r ∈ layer1 := by
  exact (show ∀ s : Row, row s ∈ layer1 from by decide +kernel) r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem step1 : layer1.all (fun a => layer1.all (fun b => decide (merge a b ∈ layer2))) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem step2 : layer2.all (fun a => layer1.all (fun b => decide (merge a b ∈ layer3))) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem step3 : layer3.all (fun a => layer1.all (fun b => decide (merge a b ∈ layer4))) = true := by decide +kernel
private theorem sound_step {A B R : List State} {a b : State}
    (ok : A.all (fun a => B.all (fun b => decide (merge a b ∈ R))) = true)
    (ha : a ∈ A) (hb : b ∈ B) : merge a b ∈ R :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok a ha) b hb)

/-- With at least two rows one can insist that every row be nonempty
without losing any parity triple, including the all-zero triple. -/
theorem many_rows (a b : Row) (rs : List Row) :
    let state := rs.foldl (fun st r => merge st (row r)) (merge (row a) (row b))
    state.1 = state.2 := by
  have invariant : ∀ (st : State) (xs : List Row), st ∈ layer2 →
      (xs.foldl (fun s r => merge s (row r)) st) ∈ layer2 := by
    intro st xs
    induction xs generalizing st with
    | nil => exact id
    | cons x xs ih =>
      intro hst
      exact ih _ (sound_step step2 hst (all_rows x))
  have h := invariant _ rs (sound_step step1 (all_rows a) (all_rows b))
  have check : layer2.all (fun st => decide (st.1 = st.2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check _ h)

def four (a b c d : Row) := merge (merge (merge (row a) (row b)) (row c)) (row d)

/-- Every attainable odd syndrome for two arbitrary linear queries still has a
realization in which each of the four pigeons occupies at least one hole. -/
theorem odd_nonempty (a b c d : Row) (q : Fin 4)
    (h : (four a b c d).1.testBit (4+q.val) = true) :
    (four a b c d).2.testBit (4+q.val) = true := by
  have found : four a b c d ∈ layer4 :=
    sound_step step3 (sound_step step2 (sound_step step1 (all_rows a) (all_rows b))
      (all_rows c)) (all_rows d)
  have check : layer4.all (fun s => decide (∀ v : Fin 4, s.1.testBit (4+v.val) = true →
      s.2.testBit (4+v.val) = true)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp check _ found)) q h


def names (r : Row) : Finset (Fin 4) := {r.1, r.2.1, r.2.2}

/-- Syndromes spanned by the available column signatures, with no row restrictions. -/
def table (s : Finset (Fin 4)) : Mask :=
  if s.card ≥ 3 then 255 else
  (List.finRange 4).foldl (fun m i => if i ∈ s then
    m ||| (1 <<< (4+i.val)) ||| ((List.finRange 4).foldl (fun n j =>
      if j ∈ s then n ||| (1 <<< (i.val ^^^ j.val)) else n) 0)
    else m) 1

private theorem row_table (r : Row) : (row r).1 = table (names r) := by
  exact (show ∀ z : Row, (row z).1 = table (names z) from by decide +kernel) r

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem table_combine (s t : Finset (Fin 4)) :
    combine (table s) (table t) = table (s ∪ t) := by
  exact (show ∀ s t : Finset (Fin 4), combine (table s) (table t) = table (s ∪ t)
    from by decide +kernel) s t

def color (rows : Fin 4 → Row) (x : Fin 4 × Fin 3) : Fin 4 :=
  if x.2 = 0 then (rows x.1).1 else if x.2 = 1 then (rows x.1).2.1 else (rows x.1).2.2

private theorem in_names (rows : Fin 4 → Row) (i : Fin 4) (s : Fin 4) :
    s ∈ names (rows i) ↔ ∃ j, color rows (i,j) = s := by
  simp only [names, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (e|e|e)
    · exact ⟨0, by simpa [color] using e.symm⟩
    · exact ⟨1, by simpa [color] using e.symm⟩
    · exact ⟨2, by simpa [color] using e.symm⟩
  · rintro ⟨j,e⟩
    fin_cases j <;> simp_all [color]

private theorem different_holes {g : Fin 4 × Fin 3 → Fin 4}
    (h : ∃ x y, g x ≠ g y) : ∃ x y, x.2 ≠ y.2 ∧ g x ≠ g y := by
  by_contra! hn
  obtain ⟨x,y,hxy⟩ := h
  obtain ⟨k,kx,ky⟩ := (show ∀ i j : Fin 3, ∃ k : Fin 3, i ≠ k ∧ j ≠ k
    from by decide +kernel) x.2 y.2
  exact hxy ((hn x (0,k) kx).trans (hn y (0,k) ky).symm)

private theorem missing_odd (s : Finset (Fin 4)) (q : Fin 4) (nz : q ≠ 0)
    (ev : (table s).testBit q.val = true) (od : (table s).testBit (4+q.val) = false) :
    (∃ i ∈ s, ∃ j ∈ s, i ≠ j) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i.val ^^^ j.val = q.val := by
  exact (show ∀ (s : Finset (Fin 4)) (q : Fin 4), q ≠ 0 →
    (table s).testBit q.val = true → (table s).testBit (4+q.val) = false →
    (∃ i ∈ s, ∃ j ∈ s, i ≠ j) ∧
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i.val ^^^ j.val = q.val from by decide +kernel) s q nz ev od

/-- For any two linear queries, every attainable query result is attained either
by an odd assignment with no empty pigeon row, by zero, or by a pair of cells
lying in distinct holes. These are forced assignments for the total-parity split. -/
theorem total_pivot (rows : Fin 4 → Row) (q : Fin 4)
    (attain : let S := four (rows 0) (rows 1) (rows 2) (rows 3)
      S.1.testBit q.val = true ∨ S.1.testBit (4+q.val) = true) :
    (four (rows 0) (rows 1) (rows 2) (rows 3)).2.testBit (4+q.val) = true ∨ q = 0 ∨
      ∃ x y, x.2 ≠ y.2 ∧ (color rows x).val ^^^ (color rows y).val = q.val := by
  let st := four (rows 0) (rows 1) (rows 2) (rows 3)
  let s := ((names (rows 0) ∪ names (rows 1)) ∪ names (rows 2)) ∪ names (rows 3)
  have tab : st.1 = table s := by
    simp only [st,four,merge,row_table,table_combine,s]
  have mem : ∀ k, k ∈ s ↔ ∃ x, color rows x = k := by
    intro k
    simp only [s,Finset.mem_union,in_names]
    constructor
    · rintro (((⟨j,h⟩|⟨j,h⟩)|⟨j,h⟩)|⟨j,h⟩)
      · exact ⟨(0,j),h⟩
      · exact ⟨(1,j),h⟩
      · exact ⟨(2,j),h⟩
      · exact ⟨(3,j),h⟩
    · rintro ⟨⟨i,j⟩,h⟩
      fin_cases i
      · exact Or.inl (Or.inl (Or.inl ⟨j,h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨j,h⟩))
      · exact Or.inl (Or.inr ⟨j,h⟩)
      · exact Or.inr ⟨j,h⟩
  by_cases od : st.1.testBit (4+q.val) = true
  · exact Or.inl (odd_nonempty _ _ _ _ q od)
  by_cases nz : q = 0
  · exact Or.inr (Or.inl nz)
  have ev : st.1.testBit q.val = true := attain.resolve_right od
  have ofalse : st.1.testBit (4+q.val) = false := Bool.eq_false_iff.mpr od
  rw [tab] at ev ofalse
  obtain ⟨⟨i,hi,j,hj,ne⟩,delta⟩ := missing_odd s q nz ev ofalse
  obtain ⟨x,hx⟩ := (mem i).mp hi
  obtain ⟨y,hy⟩ := (mem j).mp hj
  obtain ⟨u,v,hs,hd⟩ := different_holes (g := color rows)
    ⟨x,y,by simpa [hx,hy] using ne⟩
  exact Or.inr (Or.inr ⟨u,v,hs,delta _ ((mem _).mpr ⟨u,rfl⟩) _ ((mem _).mpr ⟨v,rfl⟩) hd⟩)


abbrev Selection := Bool × Bool × Bool

def oneRow (r : Row) (v : Selection) : Fin 8 :=
  Fin.ofNat 8 (((if v.1 then 4+r.1.val else 0) ^^^
    (if v.2.1 then 4+r.2.1.val else 0)) ^^^ (if v.2.2 then 4+r.2.2.val else 0))

def add (i j : Fin 8) := Fin.ofNat 8 (i.val ^^^ j.val)

def allFour (a b c d : Row) (u v w x : Selection) : Fin 8 :=
  add (add (add (oneRow a u) (oneRow b v)) (oneRow c w)) (oneRow d x)

abbrev used (v : Selection) := v ≠ (false,false,false)

private theorem row_raw (r : Row) (v : Selection) : (row r).1.testBit (oneRow r v).val = true := by
  exact (show ∀ (r : Row) (v : Selection), (row r).1.testBit (oneRow r v).val = true
    from by decide +kernel) r v

private theorem row_good (r : Row) (k : Fin 8) (h : (row r).2.testBit k.val = true) :
    ∃ v : Selection, used v ∧ oneRow r v = k := by
  exact (show ∀ (r : Row) (k : Fin 8), (row r).2.testBit k.val = true →
    ∃ v : Selection, used v ∧ oneRow r v = k from by decide +kernel) r k h

private def productRaw (s t : State) : Prop := ∀ i j : Fin 8,
    s.1.testBit i.val = true → t.1.testBit j.val = true → (merge s t).1.testBit (add i j).val = true

private def productGood (s t : State) : Prop := ∀ k : Fin 8,
    (merge s t).2.testBit k.val = true → ∃ i j : Fin 8, s.2.testBit i.val = true ∧
      t.2.testBit j.val = true ∧ add i j = k

private instance (s t : State) : Decidable (productRaw s t) := by unfold productRaw; infer_instance
private instance (s t : State) : Decidable (productGood s t) := by unfold productGood; infer_instance

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem raw_replay :
    (layer1 ++ layer2).all (fun s => layer1.all (fun t => decide (productRaw s t))) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem good_replay :
    (layer1 ++ layer2).all (fun s => layer1.all (fun t => decide (productGood s t))) = true := by
  decide +kernel

private theorem getRaw {s t : State} (hs : s ∈ layer1 ++ layer2) (ht : t ∈ layer1) :
    productRaw s t :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp raw_replay _ hs) _ ht)

private theorem getGood {s t : State} (hs : s ∈ layer1 ++ layer2) (ht : t ∈ layer1) :
    productGood s t :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp good_replay _ hs) _ ht)

theorem four_raw (a b c d : Row) (u v w x : Selection) :
    (four a b c d).1.testBit (allFour a b c d u v w x).val = true := by
  have ab := sound_step step1 (all_rows a) (all_rows b)
  have abc := sound_step step2 ab (all_rows c)
  apply getRaw (List.mem_append_right _ (show _ ∈ layer2 from abc)) (all_rows d)
  · apply getRaw (List.mem_append_right _ ab) (all_rows c)
    · exact getRaw (List.mem_append_left _ (all_rows a)) (all_rows b) _ _ (row_raw a u) (row_raw b v)
    · exact row_raw c w
  · exact row_raw d x

theorem four_good (a b c d : Row) (k : Fin 8) (h : (four a b c d).2.testBit k.val = true) :
    ∃ u v w x : Selection, used u ∧ used v ∧ used w ∧ used x ∧ allFour a b c d u v w x = k := by
  have ab := sound_step step1 (all_rows a) (all_rows b)
  have abc := sound_step step2 ab (all_rows c)
  obtain ⟨p,t,hp,ht,eq⟩ :=
    getGood (List.mem_append_right _ (show _ ∈ layer2 from abc)) (all_rows d) k h
  obtain ⟨m,n,hm,hn,ep⟩ := getGood (List.mem_append_right _ ab) (all_rows c) p hp
  obtain ⟨i,j,hi,hj,em⟩ := getGood (List.mem_append_left _ (all_rows a)) (all_rows b) m hm
  obtain ⟨u,hu,eu⟩ := row_good a i hi
  obtain ⟨v,hv,ev⟩ := row_good b j hj
  obtain ⟨w,hw,ew⟩ := row_good c n hn
  obtain ⟨x,hx,ex⟩ := row_good d t ht
  exact ⟨u,v,w,x,hu,hv,hw,hx,by simp only [allFour,eu,ev,ew,ex,em,ep,eq]⟩

/-- An assignment-level statement. The two low bits of a signature are the answers
to the two queries. Every assignment admits one of the three forced replacements
with the same answers. The first replacement has odd total parity. -/
theorem forced_replacement (rows : Fin 4 → Row) (u v w x : Selection) :
    let value := allFour (rows 0) (rows 1) (rows 2) (rows 3) u v w x
    (∃ u' v' w' x', used u' ∧ used v' ∧ used w' ∧ used x' ∧
      (allFour (rows 0) (rows 1) (rows 2) (rows 3) u' v' w' x').val = 4 + value.val % 4) ∨
    value.val % 4 = 0 ∨ ∃ y z, y.2 ≠ z.2 ∧ (color rows y).val ^^^ (color rows z).val = value.val % 4 := by
  let val := allFour (rows 0) (rows 1) (rows 2) (rows 3) u v w x
  let q : Fin 4 := ⟨val.val % 4, Nat.mod_lt _ (by decide)⟩
  have hu := four_raw (rows 0) (rows 1) (rows 2) (rows 3) u v w x
  have alt : val.val = q.val ∨ val.val = 4+q.val := by
    change val.val = val.val%4 ∨ val.val = 4+val.val%4
    have := val.isLt
    omega
  have reach : let S := four (rows 0) (rows 1) (rows 2) (rows 3)
        S.1.testBit q.val = true ∨ S.1.testBit (4+q.val) = true := by
    change (four _ _ _ _).1.testBit val.val = true at hu
    rcases alt with h|h
    · exact Or.inl (h ▸ hu)
    · exact Or.inr (h ▸ hu)
  rcases total_pivot rows q reach with ho | hz | hp
  · let t : Fin 8 := ⟨4+q.val,by have := q.isLt; omega⟩
    obtain ⟨u',v',w',x',au,av,aw,ax,e⟩ := four_good _ _ _ _ t ho
    exact Or.inl ⟨u',v',w',x',au,av,aw,ax,congrArg Fin.val e⟩
  · exact Or.inr (Or.inl (congrArg Fin.val hz))
  · exact Or.inr (Or.inr hp)

end PEqualNP.Outside.L_pcx_119.RowParity
