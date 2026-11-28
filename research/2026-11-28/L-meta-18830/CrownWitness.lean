import PEqualNP.Defs

namespace PEqualNP.Outside.CrownEightWitness

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def circuit : Circuit := ⟨[
  ⟨.or, [0, 8]⟩,
  ⟨.or, [1, 9]⟩,
  ⟨.or, [2, 10]⟩,
  ⟨.or, [3, 11]⟩,
  ⟨.or, [4, 12]⟩,
  ⟨.or, [5, 13]⟩,
  ⟨.or, [6, 14]⟩,
  ⟨.or, [7, 15]⟩,
  ⟨.and, [16, 17]⟩,
  ⟨.or, [16, 17]⟩,
  ⟨.and, [18, 19]⟩,
  ⟨.or, [18, 19]⟩,
  ⟨.and, [25, 27]⟩,
  ⟨.or, [28, 24]⟩,
  ⟨.or, [29, 26]⟩,
  ⟨.or, [25, 27]⟩,
  ⟨.and, [20, 21]⟩,
  ⟨.or, [20, 21]⟩,
  ⟨.and, [22, 23]⟩,
  ⟨.or, [22, 23]⟩,
  ⟨.and, [33, 35]⟩,
  ⟨.or, [36, 32]⟩,
  ⟨.or, [37, 34]⟩,
  ⟨.or, [33, 35]⟩,
  ⟨.and, [31, 39]⟩,
  ⟨.or, [40, 30]⟩,
  ⟨.or, [41, 38]⟩
], 42⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem certified : RepSizeAtMost (fun u v : Fin 8 => decide (u ≠ v)) 27 :=
  ⟨circuit, by simp [Monotone2, circuit], by decide +kernel, by decide +kernel⟩

end PEqualNP.Outside.CrownEightWitness
