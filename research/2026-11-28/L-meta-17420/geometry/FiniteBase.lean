import Mathlib
import PEqualNP.Defs

namespace G11Obstructions
def edges : List (Fin 11 × Fin 11) := [(0, 9),(0, 10),(1, 4),(1, 8),(2, 5),(2, 10),(3, 6),(3, 7),(4, 8),(4, 10),(5, 8),(5, 9),(6, 7),(6, 10),(7, 9),(8, 9)]
abbrev G := PEqualNP.EdgeOwnership.edgeGraph 11 [(0, 9),(0, 10),(1, 4),(1, 8),(2, 5),(2, 10),(3, 6),(3, 7),(4, 8),(4, 10),(5, 8),(5, 9),(6, 7),(6, 10),(7, 9),(8, 9)]
def independentFour : List Nat := [15,29,43,57,71,85,99,113,135,149,163,177,269,325,389,526,540,582,596,1066,1186,1546]
def verts (m : Nat) : Finset (Fin 11) := Finset.univ.filter fun i => m.testBit i.val
def masks : Nat → List (Nat × Nat)
  | 0 => [(1, 513),(2, 1025),(4, 18),(8, 258),(16, 36),(32, 1028),(64, 72),(128, 136),(256, 272),(2048, 544),(4096, 192)]
  | 1 => [(5, 531),(20, 54),(35, 1541),(42, 1287),(50, 1061),(65, 585),(68, 90),(72, 330),(80, 108),(130, 1161),(132, 154),(136, 394),(144, 172),(268, 274),(320, 344),(384, 408),(518, 1043),(548, 1046),(802, 1301),(1034, 1315),(1048, 294),(1296, 308),(1794, 1329),(2051, 1569),(2065, 549),(2096, 1572),(2564, 1586),(4100, 210),(4104, 450),(4112, 228),(4288, 200),(4352, 464),(8258, 1097),(8288, 1100),(10304, 1640),(12290, 1217),(16513, 649),(16544, 1676),(18560, 680),(20481, 705),(28704, 1732),(30720, 1760),(32777, 771),(32808, 1798),(33025, 785),(33568, 1812),(35848, 802)]
  | 2 => [(69, 603),(84, 126),(148, 190),(170, 1423),(178, 1197),(332, 346),(396, 410),(551, 1559),(566, 1079),(646, 1179),(814, 1303),(930, 1437),(1082, 1319),(1112, 366),(1162, 1451),(1176, 430),(1308, 310),(1360, 380),(1424, 444),(1806, 1331),(1842, 1333),(1922, 1465),(2069, 567),(2099, 1573),(2129, 621),(2567, 1587),(2612, 1590),(4116, 246),(4292, 218),(4296, 458),(4304, 236),(4364, 466),(4544, 472),(5144, 486),(5392, 500),(8291, 1613),(8298, 1359),(8306, 1133),(8774, 1115),(8804, 1118),(9058, 1373),(9290, 1387),(10050, 1401),(10307, 1641),(10352, 1644),(10820, 1658),(12330, 1479),(12338, 1253),(12482, 1225),(12806, 1235),(13090, 1493),(13322, 1507),(14082, 1521),(16517, 667),(16547, 1677),(17060, 1694),(18563, 1705),(18577, 685),(18608, 1708),(19076, 1722),(20485, 723),(20673, 713),(22545, 741),(28707, 1733),(28896, 1740),(29220, 1750),(30723, 1761),(30768, 1764),(30912, 1768),(31236, 1778),(32811, 1799),(32841, 843),(33037, 787),(33089, 857),(33571, 1813),(33580, 1814),(35851, 1827),(35865, 807),(35896, 1830),(36113, 821),(36611, 1841),(36620, 1842),(36656, 1844),(41064, 1870),(41824, 1884),(44104, 1898),(49289, 907),(49320, 1934),(49537, 921),(50080, 1948),(52360, 938),(53257, 963),(53505, 977),(61480, 1990),(62240, 2004),(64520, 2018)]
  | _ => []

theorem encode (X : Finset (Fin 11)) : ∃ k : Fin 2048, verts k.val = X := by
  let bs := List.ofFn (fun i : Fin 11 => decide (i ∈ X))
  let b := BitVec.ofBoolListLE bs
  have len : bs.length = 11 := by simp [bs]
  have lt : b.toNat < 2048 := by simpa [b,len] using b.isLt
  refine ⟨⟨b.toNat,lt⟩,?_⟩
  ext i
  have flag : b.toNat.testBit i.val = decide (i ∈ X) := by
    change b.getLsbD i.val = _
    simp only [b,BitVec.getLsbD_ofBoolListLE]
    fin_cases i <;> rfl
  simp [verts,flag]

def badFour (m : Nat) : Bool :=
  edges.any fun e => m.testBit e.1.val && m.testBit e.2.val

def independentIn (m : Nat) : Bool :=
  independentFour.any fun a => a &&& m == a

def hasPattern (t m : Nat) : Bool :=
  (masks t).any fun z => z.2 &&& m == z.2

set_option maxRecDepth 12000 in
theorem edges_valid : ∀ e ∈ edges, G.Adj e.1 e.2 := by decide

theorem submask {a b : Nat} (h : a &&& b = a) (j : Nat) (hj : a.testBit j = true) :
    b.testBit j = true := by
  have he := congrArg (fun x : Nat => x.testBit j) h
  simpa [Nat.testBit_and,hj] using he

theorem contain_bits {a b : Nat} (bound : a < 2048) (sub : verts a ⊆ verts b) : a &&& b = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases h : a.testBit i = true
  · have lt : i < 11 := by
      by_contra! hi
      have hi' : 2^11 ≤ 2^i := Nat.pow_le_pow_right (by decide) hi
      have zero := Nat.testBit_lt_two_pow (show a < 2^i by omega)
      simp_all
    have hp : (⟨i,lt⟩ : Fin 11) ∈ verts a := by simp [verts,h]
    have hb : b.testBit i = true := (Finset.mem_filter.mp (sub hp)).2
    simp [h,hb]
  · simp [Bool.eq_false_iff.mpr h]

end G11Obstructions
