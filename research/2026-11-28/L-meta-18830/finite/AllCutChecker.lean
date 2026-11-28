import PEqualNP.Defs
import Std.Tactic.BVDecide

namespace CrownAllCuts

abbrev Mask := BitVec 26

def opposite (v : Mask) : Mask :=
  ((v &&& 0x1555555) <<< 1) ||| ((v &&& 0x2aaaaaa) >>> 1)

def conflicts (v w : Mask) : Bool := (v &&& opposite w) != 0

def validPoint (v : Mask) : Bool := opposite v == ~~~v

def hit (v w : Mask) : Bool := (v &&& w) == 0

-- Every two signatures hit by a valid word are compatible.
theorem commonWord (s t w : Mask) (hw : validPoint w) (hs : hit s w) (ht : hit t w) :
    conflicts s t = false := by
  simp only [validPoint, hit, conflicts, opposite, beq_iff_eq, bne_eq_false_iff_eq] at *
  bv_decide

inductive Certificate where
  | node (points : List Mask) (branches : List (Mask × Certificate))

def tailCheck (smaller : List Mask → Certificate → Bool) (points : List Mask)
    (pool : List Mask) : List (Mask × Certificate) → Bool
  | [] => pool.all fun s => points.any fun w => hit s w
  | (p, c) :: bs =>
    smaller (pool.filter (conflicts p)) c &&
    tailCheck smaller points (pool.filter (fun x => x != p)) bs

def verify : Nat → Nat → List Mask → Certificate → Bool
  | 0, _, _, _ => false
  | d + 1, k, pool, .node points branches =>
    decide (0 < k) && decide (points.length < k) && points.all validPoint &&
      tailCheck (verify d (k-1)) points pool branches

def pairOptions : List Mask → List Mask
  | [] => []
  | a :: xs =>
    (((a :: xs).map fun b => a ||| b).filter fun s => !conflicts s s && (s &&& (s-1)) != 0) ++
    pairOptions xs

def options (helpers : List Mask) : List Mask :=
  pairOptions (((List.range 26).map fun i => (1 : Mask) <<< i) ++ helpers)

end CrownAllCuts
