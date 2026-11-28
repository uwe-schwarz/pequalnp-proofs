# L-meta-35561

The assignment asks for a circuit with at most one NOT that is smaller than every monotone circuit for the specified eight-input graph. Its complete Lean statement is still open.

## Formal bounds

The 15-gate monotone circuit in `seed.txt` uses output wire 22. Each line gives two earlier input indices and an operation, with 0 for OR and 1 for AND. `basis` checks the fan-in and basis. `correct` checks the full eight-input function, and `targetMatches` relates its edge-list definition to the expression used for the lower bound.

`twelveBinary` proves that any legal straight-line circuit for this function has at least 12 binary gates, allowing any number of NOT gates. Pinning input 1 false removes at least one gate. The remaining seven-input graph is isomorphic to mask 239 from the certificate in L-meta-35030, which requires at least 11 binary gates. The correspondence sends original vertices 0, 2, 3, 4, 5, 6, 7 to coordinates 7, 1, 2, 3, 0, 5, 6.

`counterexampleSizes` restricts any circuit beating every monotone circuit to exactly 13 or 14 gates. `exactCoreReads` proves that each normalized computation with at most 12 binary gates and primary-input leaves has exactly one occurrence each of inputs 1 and 3 in its source list. The proof pins these inputs separately and applies the same 11-gate certificate. A separate finite Lean proof in `DistinctReaders.lean` rules out reducing these two inputs to a shared single-bit function independent of the other inputs. Setting only vertex 0 high among the other inputs exposes vertex 3, while setting only vertex 4 high exposes vertex 1. The general monotone minimum is between 12 and 15 inclusive. Whether a 13- or 14-gate one-NOT circuit can beat it remains open.

## Finite searches

- `coverdag.cpp` permits arbitrary sharing among OR subcircuits on primary inputs. Each term ANDs two such subcircuits and the output ORs all terms. All 145 eligible bicliques were used. At budget 14 it visited 543,488 states and examined 15,741 complete covers. None worked. At budget 15 it produced a witness and verified all 256 inputs.
- `guarded.cpp` searches circuits of the form A OR ((NOT H) AND B), where A and B are ORs of unshared bicliques and H is a monotone formula on up to three binary gates. The enumeration generated 4,152 distinct possible guards and encountered 672 distinct augmented edge sets with a nonedge enabled by a guard. It examined 1,348,709 valid partitions. The smallest candidate in this family had 17 gates.
- `guarddag.cpp` permits sharing among the raw-input OR subcircuits of A, B, and H. It considers every guard that is either an OR of inputs or an AND of two ORs on nonempty disjoint sets. Of these, 3,135 guards can enable a nonedge on its two-element input. The search visited 11,127,619 states at budget 14. No witness was found. The positive control at budget 17 produced a witness and checked all 256 rows.
- `fixed_sat.py` fixed the negated signal to a primary input or a two-input AND or OR. All 16 bounded solver runs timed out. `prefix_sat.py` fixed five to seven gates from 24 different 15-gate witnesses, then fixed a NOT and searched the remaining arbitrary AND/OR tail at total budget 14. Of 40 instances, 25 returned UNSAT and 15 timed out. None returned a witness. These data cover only the listed subproblems.
- `anneal35561.cpp` searched directly for signed and monotone 14-gate circuits with four seeds each. No candidate matched all 256 rows.

The combined proof file passed the project Lean check with `--allow-sorry`. Only the final requested refutation contains a placeholder. The private file `L_meta_35561.lean` preserves the checked declarations and the original goal.
