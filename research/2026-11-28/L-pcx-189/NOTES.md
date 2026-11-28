# PHP(4,3) in Res(2)

The private certificate in `Certified51.lean` proves the bound 51. The assigned theorem asks for 50. The Lean file imports the project’s proof-complexity definitions and checks with `cd lean && lake env lean -j1 ../research/2026-11-28/L-pcx-189/Certified51.lean`. The check exited 0. The corresponding machine-readable proof is `fast-51.json`. Its 29 derived lines follow the 22 distinct PHP axioms. The certificate uses conjunction introduction and cut.

Write $A_h,B_h,C_h,D_h$ for the four pigeon variables in hole $h$. Abbreviate the disjunctions $A_h\lor B_h$ and $C_h\lor D_h$ by $U_h,V_h$. Their negations are permitted conjunctions of two literals.

| Derived lines | Conclusions |
| --- | --- |
| 2 | $U_0\lor U_1$, by cutting the $A,B$ pigeon axioms against their collision at hole 2 |
| 2 | $V_0\lor V_2$, using the $C,D$ collision at hole 1 |
| 8 | $\neg U_1\lor V_0$ and $\neg U_1\lor V_2$ |
| 8 | $\neg V_2\lor U_0$ and $\neg V_2\lor U_1$ |
| 3 | $\neg U_0\lor\neg V_0$, by three conjunction introductions on the four cross-group collisions in hole 0 |
| 6 | Empty line |

For the first eight-line block, two conjunction introductions give $\neg U_1\lor\neg C_1$ and $\neg U_1\lor\neg D_1$. Two cuts against the $C,D$ pigeon axioms give the respective conditional two-hole rows. For each remaining hole, two inferences combine those rows with the $C,D$ collision at the other hole to prove the required conclusion. The other eight-line block interchanges the two pigeon groups and holes 1 and 2.

For the six final cuts, derive $U_1\lor V_0$ and $U_0\lor V_2$, then derive $V_0$ and $U_0$. The two last cuts use $\neg U_0\lor\neg V_0$. The four pigeon rows and the four conditioned rows are each read twice. All other nonfinal lines are read once.

The original checked unit `L_pcx_191.lean` contains a 55-line witness. Pairing the pigeons gives a 53-line construction. Sharing the conditioned rows in one hole gives 52 and doing this in two holes gives 51. The searches so far certify individual witnesses and exclude specified finite local search spaces. They do not give a general lower bound of 51.

## Search scope

The 60 assignments that violate exactly one axiom split into 24 with one missing pigeon and 36 with exactly one collision. Each class is the source of a necessary branch of any refutation. I used these assignments to screen candidate formulas and to guide exact searches over finite sets of proposed inferences.

A restricted closure under cut and conjunction introduction stabilized at 24,662 candidate lines. Its SAT model allowed particular early clauses to split their uses while requiring other lines to transmit all their critical assignments. That model reproduced the 51-line construction and excluded 50 under its stated restrictions. The broader search allowed two conjunctions per line and conjunctions across holes. It produced 196,886 candidates in three rounds. The distinction between unsatisfiability in a restricted family and a solver timeout matters for interpreting these results.

The alternative certificate in `pos-end-51.json` reaches a positive same-hole conjunction before cutting it against a single collision axiom. Both 51-line variants replay using `proof.py`.
