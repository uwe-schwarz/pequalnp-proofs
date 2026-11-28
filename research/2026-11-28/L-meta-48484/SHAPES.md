# L-meta-48484 topology search

CaDiCaL reported UNSAT for all 724 encoded 13-gate topologies in the saved corpus. Each topology fixes which earlier gates feed each gate. Primary-input positions can be filled by any of the six primary inputs, and each gate can be either AND or OR. The two operands must be distinct, and every intermediate gate must be used. The SAT instances impose the target on its minimal true and maximal false assignments.

| Gate count | Distinct corpus topologies | UNSAT | Timeouts in this corpus run |
| --- | ---: | ---: | ---: |
| 11 | 293 | 293 | 0 |
| 12 | 1,484 | 1,484 | 0 |
| 13 | 724 | 724 | 0 |
| 14 | 0 | 0 | 0 |

A separate insertion search returned UNSAT for its first 110 generated topologies at each gate count from 11 through 14. These searches can overlap. The four unrestricted size searches each reached their time limit. The recorded lower bound is still 10 binary gates and the best known witness in this work uses 15 monotone gates.

To replay the 13-gate corpus run with CaDiCaL on the executable path, run the following from this directory.

```sh
python3 shapes.py 13 0 1 3 cadical
```

The final line of each corpus log gives counts by solver exit code. Code 20 means UNSAT. These are computational results for the stated topology families. [13-gate solver log](all-shapes13.log) · [SAT encoding](msynth.py) · [Lean bounds](L_meta_48484.lean)
