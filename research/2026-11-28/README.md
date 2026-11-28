# Circuit and proof-complexity research, 2026-11-28

This collection records results for 24 PEqualNP research units. Each directory includes the assigned Lean proposition in `statement.txt`. The research files use project commit `d3f06244048108369c998cb226e13f346e46809f`. All 24 unrestricted assignments remain open in this work. Two earlier assignments were submitted separately and merged. [L-meta-217](https://github.com/open-goat/pequalnp-proofs/pull/2853) · [L-meta-19236](https://github.com/open-goat/pequalnp-proofs/pull/25019)

## Exact size for a restricted circuit model

For any projective plane of positive order q satisfying the project axioms, the minimum number of gates in a monotone, fan-in-two incidence circuit with **zero crossed AND gates** is exactly **(q + 1)³**. A crossed AND has two operands whose supports both include point inputs or both include line inputs. The result gives 64 gates at order 3, 125 at order 4 and 8,000,000 at order 199.

The lower bound counts incident pairs and the edges of a matching. For a square bipartite graph without a four-cycle, a matching of size k gives a zero-cross lower bound of |E| + k − 1. A projective plane admits a perfect matching. For the upper bound, build an OR of the points on each line, AND it with the line input, then OR together the results. Lean checked the lower bound and the matching construction.

For circuits with c crossed ANDs, let b count those whose operands each have both point and line support. Lean also checked the assigned block-extraction conclusion under either 45c ≤ 19q or 3(c + b) ≤ 2q. At q = 199 these conditions cover c ≤ 84 in general and c ≤ 132 when b = 0. The axiom audit of the principal declarations lists `propext`, `Classical.choice` and `Quot.sound`. [Lean proof](L-meta-8433/SmallCrossStandalone.lean) · [Derivation](L-meta-8433/ManyCross.md)

## Results by assignment

| Unit | Result and scope |
| --- | --- |
| [8433](L-meta-8433/ManyCross.md) | Exact zero-cross size and bounds for circuits with a bounded number of crossed ANDs, as above. A separate note studies how a mixed AND filters nonincident pairs. |
| [8837](L-meta-8837/L_meta_8837.lean) | Checked semantic lemmas for monotone wires and incidence rectangles, including concentration of a sound rectangle on a point or a line. |
| [9248](L-meta-9248/NOTES.md) | A Lean-checked 14-learned-clause RUP refutation of PHP(5,4), with a checked lower bound of seven from the project. The proposed exclusion through 12 clauses remains open. |
| [9348](L-meta-9348/geometry-ideas/RESULT.md) | An exhaustive computation rules out a cover by 14 of the 168 hyperoval rectangles. The best 14-rectangle examples cover 334 of 336 nonincidences, checked in Lean. The unrestricted 14-cover question remains open. [Explicit rectangles](L-meta-9348/Almost.lean) |
| [9829](L-meta-9829/L_meta_9829.lean) | Bounds of 29 through 54 gates for the 24-input function, including a signed gate-elimination lower bound and an explicit circuit for the upper bound. |
| [17420](L-meta-17420/circuit/RESULTS.md) | Lean proved that if exactly three edges are absent from the top-gate pairs in G11, the two junk ANDs are incomparable and both feed one common top AND. A separate Lean certificate gives a finite reduction to 11, 47 and 96 edge masks for t = 0, 1 and 2 respectively. Proving every candidate circuit misses an edge of each relevant mask would finish the reduction. [Finite certificate](L-meta-17420/geometry/ObstructionCert.lean) |
| [17641](L-meta-17641/RESULTS.md) | The optimum for the six-line incidence graph lies between 23 and 29 gates. The lower bound combines finite computations and gate elimination. Lean checked the 29-gate upper bound. Target 28. |
| [18541](L-meta-18541/L_meta_18541.lean) | A 52-gate construction computes all five required outputs. The direct pencil construction also has a sharing lower bound. Target 50. |
| [18615](L-meta-18615/L_meta_18615.lean) | For a monotone wire correct on all incident pairs with at most 12 leaks, at least 48 incident pairs fire the wire while neither corresponding singleton fires it. |
| [18683](L-meta-18683/RESULTS.md) | A 22-gate circuit passes all 40 examples. Lean gives the same lower bound for shared star constructions. Target 21 in the unrestricted model. |
| [18830](L-meta-18830/NOTES.md) | A 27-gate witness for the eight-by-eight crown, a restricted optimum of 27 and additional exclusions for comparison circuits. The finite checker includes 155 normalized cases. The general target is 25. |
| [18878](L-meta-18878/RESULTS.md) | A computational lower bound of 23 and a Lean-checked 29-gate upper bound on the 177 promised examples. Lean also classified all 131,072 assignments to the 17 inputs. Target 28. |
| [18974](L-meta-18974/RESULTS.md) | The 64-gate star construction meets the 16 orbit tests. Lean proves these tests give the full plane incidence function under the unit's hypotheses. Restricted pencil replacements and their gate costs are documented. Target 63. |
| [19022](L-meta-19022/RESULTS.md) | A 19-gate witness and a rectangle lower bound passed Lean. Two restricted eight-gate residual subproblems were excluded computationally. Target 18. |
| [19222](L-meta-19222/NOTES.md) | A 43-gate circuit passes all 256 input pairs. The five-gate preprocessing search exhausted 347,912 symmetry classes on the compact core, within the specified formula-completion architecture. Target 42 for general circuits. |
| [20579](L-meta-20579/range12/RESULTS.md) | A 183-gate circuit with a single NOT computes all 1,024 promised pairs. The NOT has mask 0x0c on row 0, columns 0–5, using that explicit probe order. The lease specified the mask and omitted its probe order. Lean also proves the exact OR cost of 149 for the reference construction's 32 fixed factors. Target 170. |
| [33565](L-meta-33565/NOTES.md) | A 15-gate monotone witness and a signed lower bound of 13 binary gates. Any counterexample must have exactly 14 gates, one NOT and a unique normalized binary reader of input 2. |
| [35561](L-meta-35561/RESULTS.md) | A 15-gate monotone witness, a signed lower bound of 12 binary gates and restrictions on primary-input readers. A signed improvement would need exactly 13 or 14 total gates. |
| [48484](L-meta-48484/L_meta_48484.lean) | A 15-gate monotone witness and a 10-binary-gate signed lower bound for the six-input function. All 724 encoded 13-gate topologies in the corpus returned UNSAT. [Search details](L-meta-48484/SHAPES.md) |
| [49613](L-meta-49613/L_meta_49613.lean) | A 15-gate monotone witness. In a 14-gate counterexample with one NOT, each of inputs 1, 2 and 4 must feed exactly one normalized binary gate. |
| [52242](L-meta-52242/L_meta_52242.lean) | A 15-gate monotone witness. Specializing a seven-input certificate gives a 14-gate lower bound in the case with a NOT, leaving exactly 14 total gates as the counterexample size. |
| [52403](L-meta-52403/L_meta_52403.lean) | A 15-gate monotone witness on all 256 truth-table rows. A signed circuit that beats it must have at most 14 gates. |
| [pcx-119](L-pcx-119/NOTES.md) | In resolution over linear equations, the available Lean certificates give 48 through 58 lines for PHP(4,3). A hand proof gives a 60-line lower bound for the specified two-pair occupancy-parity architecture. Target 51. [Counting argument](L-pcx-119/affine-design/pair-parity.md) |
| [pcx-189](L-pcx-189/NOTES.md) | A Lean-checked 51-line Res(2) refutation of PHP(4,3), with a machine-readable trace. Target 50. |

## Using the certificates

For the projective-plane result, run the following from the repository root with the project's Lean toolchain.

```sh
cd lean
lake build PEqualNP.Outside.L_meta_4592 PEqualNP.Outside.L_meta_7007
lake env lean -j1 ../research/2026-11-28/L-meta-8433/SmallCrossStandalone.lean
```

The unit notes were written during the searches. The word “private” in those notes refers to checks performed before this publication. The notes identify the checked declarations, finite search spaces and remaining cases. Some integrated Lean development files retain a `sorry` in the final open assignment. A successful elaboration of those files verifies their completed declarations subject to their stated hypotheses. The standalone plane proof and individual certificate files have their own entry points. Some certificates import a sibling module, which must first be compiled to an `.olean` and placed on `LEAN_PATH`.

The source for the two exhaustive hyperoval searches includes build and replay commands. The 183-gate circuit has an independent Boolean evaluator. Its tape uses gate operation, first input and second input in that order. Time-limited search runs elsewhere in the collection leave their unfinished cases open. [Hyperoval replay](L-meta-9348/geometry-ideas/RESULT.md) · [Circuit evaluator](L-meta-20579/range12/audit.py) · [183-gate tape](L-meta-20579/range12/phi-start.txt)
