# Range 12 of L-meta-20579

All local and phi jobs reached their configured stopping conditions on 2026-11-28. The best circuit found with a single NOT has 183 gates. The target is 170. The search leaves the range open.

## Checked circuit

`phi-start.txt` records one gate per line as three integers. Operation codes 0, 1 and 2 denote AND, OR and NOT. The second operand field is unused for NOT. Inputs 0 through 31 are row indicators, inputs 32 through 63 are column indicators, and gate j writes wire 64+j. Output is wire 246. Gate 141 writes the sole NOT result to wire 205.

`audit.py` evaluated all 1,024 row-column pairs independently by scalar Boolean gate evaluation, using the hexadecimal matrix from the leased statement. Exactly 411 outputs are true. `Certificate.lean` verifies the fan-in, gate count, unique NOT location, mask and representation of the full table. The row-major six-bit convention assigns bit j to row 0 and column j for j from 0 through 5. The calculated mask is 0x0c. The range metadata gives the label “NOT output mask 0c” and does not specify the probe order. The six-bit calculation and the label are recorded separately.

## Exact cost of the posted factor arms

The posted 180-gate construction first computes the ORs of 32 specified masks of the 64 raw input variables, then uses 16 AND gates and 15 OR gates. The masks are in `arms.txt`. For precisely this family, Lean proves that `HasOrCost 64 family c` holds exactly when 149 ≤ c. Consequently, the existing 149-gate OR prefix is already optimal for these masks. This leaves changes to the masks and to the architecture available.

The lower bound uses a global ordering of the raw inputs and 149 pairs consisting of a raw input and a target arm. Every selected input has a smaller neighbor in its arm. For each fixed selected input, the earlier-input sets in its selected arms are pairwise disjoint. Trace that input backwards from an arm's output until its wire's least input changes. The responsible OR gate has that input as the larger of the least inputs of its two operands. Its smaller representative belongs to the same arm. A single gate cannot serve two distinct selected pairs. `Packing.lean` proves this injection for arbitrary OR circuits, and `ExactArms.lean` checks the finite certificate in `order.txt`. `UpperPacking.lean` and `OptimalArms.lean` replay the posted circuit's first 149 gates and establish the matching upper bound. The axiom audits of both bounds list propext, Classical.choice and Quot.sound.

Every arm in this instance omits at least one row and one column. An OR of raw indicators has the same one-row/one-column table as an arm only if it uses the identical raw mask. In fact the false pairs form the Cartesian product of the omitted row set and the omitted column set; their projections recover both nonempty complements.

## Search results

- The dictionary optimizer produced a signed seed with 184 gates. A component rewrite on phi reduced this to the checked 183.
- The deeper local rewrite search completed 4,396 rounds and 2,993 exact function-preserving changes with best size 183.
- The search for a useful complementary factor examined 141,498 admissible boundary masks and verified 58 complete circuits. Its best size was 184.
- A separate search over 654,593 disjoint rectangle-pairing moves recovered an unsigned 180-gate construction.
- The packing search examined 16,398,255 raw-input orders and found the tight 149-charge certificate. The finite certificate directly verifies its result without repeating the search.

No complete 170-gate witness was found or submitted. The computational search limits do not constitute a proof of infeasibility.
