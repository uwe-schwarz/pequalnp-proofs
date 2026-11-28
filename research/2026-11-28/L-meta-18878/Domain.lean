import Mathlib

namespace PEqualNP.Outside.L_meta_18878_domain

def width : Nat := 17

def cone (m : Nat) (up : Bool) : Nat :=
  (List.range width).foldl (fun w i =>
    let rhs := w <<< (2 ^ i)
    if m.testBit i then if up then rhs else w ||| rhs
    else if up then w ||| rhs else w) 1

def positiveEdges : List Nat := [65, 80, 129, 130, 160, 257, 260, 514, 520, 1026, 1028, 2052, 2056, 2064, 4097, 4104, 8208, 8224, 16386, 16400, 32772, 32800, 65544, 65568]
def lineTriples : List Nat := [35, 28]
def pointTriples : List Nat := [448, 4288, 4416, 33344, 66624, 10304, 18496, 24640, 4480, 1664, 17024, 17536, 41088, 73856, 98432, 8960, 3328, 34048, 35072, 82176, 17920, 6656, 68096, 70144, 35840, 13312, 71680, 26624, 53248, 106496]
def packed : List Nat := [281543717167105, 651160092454932, 985600698181675, 1267221783511097, 1760052214155338, 2305685010485361, 2692893580236939, 3537610689826982, 4523391793434826, 4875373125320963, 5790441807626534, 6265860495411532, 7110594856223088, 9081967958958530, 9346005670588934, 10437219664876067, 11264241484087890, 11968461732612741, 13569900619899585, 14115679579419397, 18022236323324712, 18269601219499016, 18692019943695382, 19501647178892338, 20698483063532672, 21472925960184992, 23672903176834307, 25907935866160450, 27597954511547904, 31556677642882593, 7654115080]
def adjacency : List Nat := [71, 282, 564, 1128, 417, 1666]

def forbiddenRow (i : Nat) : Nat :=
  let b := ((packed.getD (i / 5) 0) >>> (11 * (i % 5))) % 2048
  (b <<< 6) ||| ((List.range 6).foldl (fun w j =>
    if adjacency.getD j 0 &&& b = 0 then w ||| (1 <<< j) else w) 0)

def forbidden : Nat := (List.range 153).foldl (fun w i => w ||| cone (forbiddenRow i) false) 0
def permitted : Nat := (positiveEdges ++ lineTriples ++ pointTriples).foldl (fun w i => w ||| cone i true) 0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem exact_partition : (forbidden &&& permitted) = 0 ∧
    (forbidden ||| permitted) = (1 <<< (2^width)) - 1 := by decide

end PEqualNP.Outside.L_meta_18878_domain
