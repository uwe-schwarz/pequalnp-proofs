# L-meta-33565

The target detects an edge of an eight-vertex graph. Vertex 2 is adjacent only to vertex 6. The other neighbors of vertex 6 are 0, 3, and 4. The monotone circuit in `seed.txt` has 15 gates and agrees with all 256 truth-table rows. Its columns are the first input, the second input, and the operation, with 0 for OR and 1 for AND.

## Lower bounds and the remaining case

Deleting vertices 2 and 6 leaves six vertices, in the order 0, 1, 3, 4, 5, 7. In that local numbering the four missing edges are (0,1), (1,2), (2,3), and (3,4). The truth word is `0xfffffffefefeeea0`. The signed certificate `low126` in L-meta-30704 proves a ten-binary-gate lower bound. The first witness in `core_mixed.log` achieves ten with monotone gates on all 64 rows. This fixes the optimum at ten even if NOT gates are free.

Setting input 2 to either value leaves input 6 essential. In both branches, subsequently setting 6 to false gives that six-variable graph. Two-gate elimination on input 2 followed by one-gate elimination on input 6 therefore gives a signed lower bound of 13 binary gates for the full graph.

The 12-gate signed lower bound `ptopL` from L-meta-10544 also applies directly after setting input 2 to false. The corresponding seven-variable Boolean function maps its active inputs 0, 1, 3, 4, 5, 6, 7 to certificate coordinates 6, 3, 2, 1, 0, 4, 5. The other branch, with input 2 true, has an 11-gate monotone witness obtained by OR-ing the optimal six-input circuit with input 6. Consequently two-sided elimination on input 2 alone cannot raise the signed bound to 14.

A counterexample to the requested replacement would have exactly 14 total gates, of which 13 are binary and one is a NOT. In the normalized physical circuit there must be exactly one binary gate directly reading input 2. In the signed straight-line program the first intermediate depending on input 2 cannot become constant upon setting input 2 to false. Otherwise one more gate disappears from the false cofactor, contradicting its 12-gate bound. The private file `Strong.lean` combines the original 10544 certificate, its circuit transfer, and those structural restrictions.

## Witness searches

The parent search and the local constrained searches found multiple 15-gate full graph witnesses. The size-14 question remains open. The prefix enumerator produced many 10-gate six-input circuits. Available signals from the first 67 distinct banks of six-input circuit wires were tested exhaustively with up to four additional monotone gates on all original inputs. None yielded the full function. Circuits can arrange their gates differently, so that result applies only to those 67 starting banks. The rows used for the monotone suffix search are all minimal true inputs and all maximal false inputs.

The core search logs use operation, first input, second input. These differ from the column order in `seed.txt`.

The six-core exploration stopped with 483 separately emitted circuits. The subsequent five-gate suffix enumeration completed 22 starting banks after dropping the last gate of a ten-gate core. It found no full target in those completed banks.

## Verification

The official partial project check for `L_meta_33565.lean` succeeded with 18,425 jobs. The result is in `check-fixed.log`. The stronger integration, `Strong.lean`, also passed Lean with exit code zero; `strong-fixed.log` records its output. Both files retain one incomplete branch at exactly 14 total gates. Every bound, the witness, the first-reader restriction and the unique-reader count appear before that branch and passed the kernel checks.
