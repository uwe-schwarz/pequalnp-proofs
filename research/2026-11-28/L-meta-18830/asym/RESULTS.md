# Crown interface search

No complete 25-gate witness was found. The negative results below concern circuits that compute ORs of primary inputs and then supply those designated wires to a monotone AND/OR circuit. The circuit may use a singleton input as one of the designated wires.

## Six or fewer designated wires

The enumerations exclude every such circuit at budget 25 when its tail uses at most six designated wires. At budget 26, the only six-wire interface left after testing all tails through nine gates has the eight signatures 1, 2, 12, 20, 24, 36, 40, 48 on both sides. Its OR prefix costs 16 gates. The tail would need exactly ten gates. These are finite C++/Python searches. The unrestricted project statement is open.

For each label i, let Pᵢ and Qᵢ denote the sets of features enabled by its left and right inputs. The off-diagonal entry (i,j) presents Pᵢ ∪ Qⱼ to the tail. The eight rejected diagonal words Dᵢ = Pᵢ ∪ Qᵢ form an antichain. Each Pᵢ and Qᵢ must be a subset of Dᵢ that is contained in none of the other Dⱼ. Conversely, these conditions guarantee that every off-diagonal word avoids containment in every diagonal word, so some monotone tail separates them.

Four coordinates do not admit an antichain of size eight. On five coordinates there are 115 labeled eight-element antichains and seven up to permutation. The directed assignments reduce to seven symmetric and two asymmetric tail specifications. An exhaustive search for the minimum OR-prefix cost and direct bounded SAT or support lower bounds eliminated every tail size affordable through total budget 26. The five-wire source files are `general_codes.py`, `general_symmetric.py`, `exact_prefix.py`, and `bank_sat.py`.

On six coordinates `six.cpp` lists all 1,613,250 labeled antichains of size eight, grouped into 3,164 coordinate-permutation orbits. The directed assignments number 10,108,698 across representatives. Reversing an OR network with 16 primary inputs and six designated outputs turns a p-gate prefix into a circuit with p − 10 OR gates for the 16 membership signatures on six variables. In reverse, collect the signals at each wire from its readers and its output designations. Summing input count minus one over all wire aggregations gives the stated cost in both directions. All unused gates and signals can first be deleted.

A six-source tail that uses all its inputs requires at least five gates. The reversed prefix can therefore use at most eleven ORs at total budget 26. `six_banks.cpp` and `six_symmetric.cpp` find the exact cost within that cap by enumerating proper subset-union decompositions. A cheaper circuit that uses fewer tail coordinates is covered by the smaller-coordinate enumeration. There are 9,626 inequivalent affordable asymmetric tail specifications and 1,230 representative symmetric interfaces after the prefix filter. The asymmetric enumeration identifies global left-right reversal, permutations of coordinates and identical monotone truth constraints.

`exact_dag.cpp` enumerates connected binary DAGs with six essential sources and a prescribed gate count. A depth-first traversal introduces each source or gate once and represents every further use as a reference to a previously completed wire. With r gates and six distinct sources, exactly r − 5 such references occur. At every gate visit the child with more previously unseen reachable gates first. Thus its subtree introduces at least as many gates as the other child; all qualifying plane tree shapes are explicitly generated. New source labels are assigned in encounter order. The swap orbit of the output truth table restores all coordinate permutations. A gate computing an already available truth table is redundant in a minimum circuit. Enumerations with r equal to 5, 6, 7, 8, 9 produced 5,504, 30,666, 124,886, 398,534, and 1,026,108 distinct labeled truth tables respectively at those exact lengths. A positive control reconstructed a five-gate disjoint-product circuit. The corresponding output logs record the number of target interfaces reached by each budget. `atlas.cpp` also checked all formula tails affordable through total budget 26 on the asymmetric interfaces.

## Other searches

- The asymmetric graph-template search sampled 3,186 distinct indicator banks and reduced these to 225 distinct tail tasks. All greedy prefix costs were confirmed optimal by transposing and reconstructing the forward circuits. No formula tail fit at total budget 25 or 26.
- Sampling 122 read-once AND/OR templates on five through eight leaves gave a best construction of 27 gates.
- On phi, bounded SAT resynthesis of 48 tails of a known 27-gate circuit returned 38 UNSAT and 10 timeouts. A further 120 whole-circuit neighborhoods returned 45 UNSAT and 75 timeouts.
- Direct stochastic search produced 25-gate circuits correct on 63 of 64 inputs. The remaining error was accepting one diagonal entry. Exhaustive trials changing up to two arbitrary gates in 384 reordered candidate circuits failed at both 25 and 26 gates.


## Nested mixed gates

The search also admitted ANDs before later OR gates in the encoding.

- In 34 low-cost OR prefixes, replacing one or two of six final features by arbitrary mixed ANDs of accessible wires yielded 14 distinct separable tail specifications. Exhaustive formula search and full six-source DAG enumeration through the appropriate 5–8-gate budgets found no witness.
- Three especially small prefixes yielded 120 separable seven-feature specifications with one or two mixed AND features. There was no formula tail within budget, and full seven-source DAGs up to eight gates gave no witness. The largest such search enumerated 5,864,770 labeled functions at exactly eight gates.
- An independent rewrite changed an internal OR into an AND with two arbitrary earlier wires, requiring that the changed wire feed a later OR. Across 58 prefixes, 73,001 distinct replacements were tried with all six designated outputs and the option to add a seventh feature consisting of any raw input. Only 33 distinct separable tail specifications remained. No affordable formula was found. Exhaustive testing at seven gates for tails using all six or all seven wires in the respective cases gave no witness.
- For the sole symmetric six-OR-wire case still open at total size 26, an unrestricted 10-gate SAT attempt and all six cases fixing the type of the first binary gate reached their time limits. The first-gate split uses the symmetries exchanging the two singleton labels and permuting the four remaining coordinates. The result at 26 for this case remains unknown.

The nine-gate mixed seven-feature test also finished for its single affordable specification. It enumerated 34,660,537 labeled seven-source functions and found no witness. Across 120 separate bounded SAT instances on mixed seven-feature data, 49 were UNSAT and 71 timed out.
