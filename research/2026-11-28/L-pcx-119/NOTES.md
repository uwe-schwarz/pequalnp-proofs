# PHP(4,3) in resolution over linear equations

The assigned theorem asks for a refutation with at most 51 lines. The checkout contains a Lean-checked 58-line witness and a Lean-checked lower bound of 48. The desk reports a separate 52-line computation. I did not obtain that witness or a 51-line proof.

## Checked upper bound

`Upper58.lean` certifies the concrete list from merged unit L-pcx-123 against its actual length, 58. The earlier theorem states a ceiling of 59. The 58 rows consist of four pigeon axioms, eighteen collision axioms, and 36 resolutions on single variables. The check exited 0.

## Checked necessary conditions for short refutations

`Shape.lean` imports merged L-pcx-118 and proves `short_shape`. First deduplicate the proof, remove tautologies, and take the reachable graph ending at the first contradictory line. Write `w` for its number of weakening inferences and `s` for the number of reads in excess of one on its nonfinal lines. Then

- The graph has 22 axiom nodes and exactly `43 + w + s` nodes.
- At least two distinct nodes are each read multiple times. In particular, `s ≥ 2`.
- With at most two weakenings the graph has at least 49 lines.
- A witness with at most 51 lines has a normalized representation with at most six weakenings.
- At 48 lines the normalized proof has exactly 22 axioms, three weakenings, 23 resolutions, and two extra reads. The two extra reads belong to distinct lines, so each is read exactly twice.

The two-read result strengthens the imported proof's one-entry argument. The argument works whenever the normalized graph has a single multiply-read node, regardless of the size of its indegree. The finite certificate considers all 4,095 possible final linear forms. I rebuilt that upstream module and checked the new structural proof against its compiled declarations.

`TotalPivotFull.lean` proves `forced_replacement` directly on Boolean assignments. Two arbitrary parity queries assign a two-bit signature to each cell. Each attainable query result is realized by an odd assignment with every row nonempty, the zero assignment, or an assignment selecting two cells in distinct holes. Thus the assignments forced through a common line when branching on the parity of all 12 variables meet every nonempty fiber of two queries. Its proof also shows that for two or more rows, requiring every row to contain a true cell preserves the entire set of signatures of the two queries together with total parity. Both lemmas passed Lean with no proof gaps.

## Computational classification for the 48-line case

This section describes a finite search and the mathematical reduction connecting it to proof shapes. The general reduction and the full search are not formalized in Lean.

The two children of a final pivot send an assignment down the child whose pivot literal it falsifies. Each of the 22 axioms has critical assignments falsifying that axiom alone. A pigeon axiom has six and a collision axiom has two. If an axiom's critical assignments lie on both sides of the final pivot, both branches reach its unique axiom node. A path into this common part of the proof from one side meets a node with multiple readers. The imported `Bridge.entry_exists` gives this conclusion for forced assignments.

When there are at most two such entry nodes, let `U` be the union of their falsifying affine spaces. A critical class meeting `U` must lie in `U` in its entirety. An assignment in `U` must violate an axiom with its critical class in `U`. An assignment outside `U` must violate an axiom whose critical class is outside `U` and entirely on the assignment's side of the final pivot. These conditions constrain the possible pair of affine spaces.

Every proper affine space lies in an affine hyperplane. If the union of two proper affine spaces is the whole cube, the spaces are complementary hyperplanes. After removing false equations with empty support, their clauses would be complementary unit equations and could resolve directly to the empty clause. Both common nodes have index at most `r-2` where `r` is the final index, since both are reachable from both distinct children. In a minimum refutation this would give a shorter proof. For a proper union it suffices to enumerate enclosing hyperplanes with different normals, or a single hyperplane when both spaces can be contained in one.

`twospaces.cpp` enumerates the 86 pigeon/hole symmetry classes of all 4,095 possible nonzero pivots. `twodeep.cpp` searches subspaces within these envelopes. If an assignment must be excluded from one of the spaces, every candidate surviving that exclusion lies in a codimension-one subspace of the current space that excludes the assignment and contains its required points. `twotight.cpp` propagates mandatory critical classes and takes the affine hull of each set of points that the other constituent cannot cover. Search bounds are enforced and reported separately from completed exclusions.

The first pass closed 74 classes, found admissible candidate unions in four classes, and reached its search limit on eight classes. The second pass closed all eight remaining classes. Exactly 45 pivots meet the necessary conditions, one for each nonempty subset inside one hole. The remaining 4,050 meet at least two holes and were excluded by this calculation. An admissible union alone supplies no derivation. In particular none of these results settle the 51-line goal.

The complete orbit inventory is `two-orbits.txt`. The two rounds of subspace search are in `two-deep-phi.log` and `two-tight.log`. The stand-alone Lean theorem about total parity independently confirms the geometric obstruction for that pivot.

## Positive search

I replayed 200,000 randomized ordinary-resolution expansions of 1,627 five-clause reverse-unit-propagation traces from the smaller PHP(4,3) experiment under L-meta-9248. The shortest resulting expansion had 60 lines. Ordinary resolutions are legal steps here.

I also projected the two-pigeon grouping from Res(2) unit L-pcx-189 into parity-equation clauses. A same-hole conjunction of two negated cells can be approximated by its even-parity equation. Local basis changes give equivalent representations of disjunctions. I generated candidate lines in those coordinates and tested exact resolution and semantic weakenings. Weakening was recognized by inclusion of the row spaces of the falsifying affine equations. The first pool had 2,348 lines and 71,646 possible inferences. A second pool with explicit weakening followed by a cut had 5,282 lines and 110,394 inferences. Both searches preserved the 58-line witness. The SAT search in `forest.py` imposes extra restrictions on depth and sharing, so its unsatisfiability results apply only to its reported families.

The broadest pool contained 135,445 linear clauses over 18 forms. I generated 680,628 weakening edges and 532,140 resolution edges under the restrictions in `broad.cpp`. After retaining reachable lines on paths to the empty clause, 15,470 clauses and 649,044 inferences remained. The final 115-second search evaluated 3,536 candidate proof constructions and returned the 58-line baseline. The denser unrestricted graph expansion was stopped once the same candidate clauses had been exported. The timed search gives no lower bound on the full pool.

For the four surviving pivot classes, `tworeduce.cpp` also looks beyond the simple case in which both spaces are hyperplanes and their union is precisely the complement of a collision's falsifying space. It found another admissible pair for each of the four classes. Representative dimensions and defining equations are in `two-reduce.log`. The constraints tested here leave all four classes open.

To check the Lean files from the repository root, build the imported module once with `cd lean && lake build PEqualNP.Outside.L_pcx_118`. Then use `lake env lean -j1 ../research/2026-11-28/L-pcx-119/Shape.lean` from `lean`. The same command applies to `TotalPivotFull.lean` and `Upper58.lean`; those two files only need the project definitions.
