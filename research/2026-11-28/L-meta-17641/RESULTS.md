# L-meta-17641

The six posted lines have point neighborhoods

| Line | Incident points |
| --- | --- |
| 0 | 0, 1, 3, 9 |
| 2 | 2, 3, 5, 11 |
| 5 | 1, 5, 6, 8 |
| 6 | 2, 6, 7, 9 |
| 11 | 1, 7, 11, 12 |
| 12 | 0, 2, 8, 12 |

Lines 0, 5 and 11 meet at point 1. Lines 2, 6 and 12 meet at point 2.
The nine cross-intersections are distinct. The extra input is the OR
of the two hub points. Points 4 and 10 are irrelevant.

`Upper29.lean` is a Lean-checked 29-gate witness for exactly the requested
function and validity conditions. Its symbolic checker follows the accepted
companion L-meta-17643. The command from the repository root was

    cd lean
    lake env lean ../research/2026-11-28/L-meta-17641/Upper29.lean

`StarCost.lean` checks the counts of all line-centre choices, all pairwise
line intersections, and the 24 incidences. Assigning each edge to a centre
and combining the resulting stars costs 24 plus the number of used centres
minus one. The six lines are the only centre choice attaining 29. Every
different line-centre selection needs at least 32 gates by this method.
The same accounting holds for products of two pure ORs combined by ORs:
every rectangle belongs to a single star since two lines share one point,
and a nontrivial OR of inputs can be shared by distinct rectangles only
within the same star. Grouping their assigned edges cannot increase the
cost. The free OR contains two points without a common selected line.

## Checks on arbitrary nested circuits for selected blocks

A monotone circuit is determined for this question by its values on all
minimal true inputs and all maximal false inputs. For a selected incidence
subgraph these are the incident pairs and the maximal independent sets.
The helper column is evaluated as the actual OR of the two point bits on
each such test. The whole target uses 24 positive and 52 negative rows.

Two unrestricted stars cannot be substituted at a cost of eight gates.
Two intersecting stars have nine essential raw inputs. With the supplied
helper, each raw hub is still individually indispensable if its star is
selected. For either hub, hold the other hub on, activate just the selected
incident line of the hub being challenged, and set all other points off.
If only one hub is present in the block, pinning the other false makes the
helper an alias for an existing input. An eight-gate circuit on nine raw
inputs would be read-once. The two-star graph contains an induced
four-vertex path, which has no monotone read-once formula.

When several private points have exactly the same selected neighbors,
one may merge them into a single input. Pinning all but one of these
points false saves at least one binary gate for each pin. Replacing the
representative by their OR gives the reverse construction. Points appearing
inside a helper are kept separate.

For an m-input circuit with g binary gates, all raw inputs essential and
all gates live, the number of reads beyond the first, summed over raw and
computed signals except the output, is g+1-m. For the full helper case
this counts the helper as a source when read. A circuit with positive
excess has an earliest repeatedly read signal. Its defining cone is a
read-once formula over exclusive raw sources. Replace that cone by two
copies of its output signal and reduce the excess by one. This handles
fanout greater than two by iterating. A circuit with zero excess is a
read-once formula. Dropping unused gates and padding a formula using an
idempotent duplication covers smaller bounds as well.

`formula.cpp`, `excess.cpp`, and `grouped.cpp` implement this classification.
The latter makes the same finite search faster by splitting only on feasible
components. For an OR split, every positive test must have a child that
distinguishes it from every negative test. If an atom is its sole possible
distinction on any such comparison, that atom must be in the chosen child.
All forced atoms for the same positive test belong to the same child. The
AND case is dual. The recursive check tries all viable allocations of the
tests. Each shared formula is recorded as a truth column on the complete
boundary. The programs and negative computation logs give independent
finite calculations. The global lower bound derived from them has not been
formalized in Lean.

- Three selected lines through one hub need 14 gates. The original 13-gate
  hypothesis reduces to seven gates on the compressed pencil. The complete
  SAT encoding is UNSAT (`sat-21.log`). The 14-gate control succeeds
  (`control-pencil3-14.log`).
- Three selected lines through two hubs also need 14 gates. With the free
  OR in use the hypothetical circuit has at most one excess after
  compression. Without the helper it has at most two. Both searches are
  complete (`formula7-correct.log`, `mixed3-without.log`, and
  `grouped7.log`). The 14-gate control succeeds.
- Four selected lines split 3+1 between the hubs need 19 gates, whether
  or not the helper is read. The two complete exclusions of 18 are
  `grouped23-helper.log` and `grouped23-all.log`. The 19-gate star
  construction is immediate.
- Consequently the full function needs at least 21 gates: keep the 3+1
  block and pin the other two line inputs false. When each is pinned it
  remains essential and constant propagation removes at least its reader.
- In a two- or three-line replacement one can also reuse every point OR
  from any compatible binary tree of each remaining star. Restricted to
  the active points, a retained star supplies any pairwise nested or
  disjoint subsets of its four points. Define a feasible source library
  to be one distinguishing every positive row from every negative row.
  A connected g-gate computation reads at most g+1 distinct sources.
  `features.py` enumerates the libraries meeting the bound, and
  `basiscert.cpp` checks their possible shared subcircuits. The same-group
  and mixed cases for two and three stars give 1, 1, 50, and 13 libraries
  in all. None works (`cert-bases.log`). Every active raw input is still
  a compulsory source. For a selected incident pair (p,l), compare it to
  line l together with all points outside l. An OR from another line
  containing p also contains a point outside l, so only p distinguishes
  the two tests on the point side. A line bit must be read directly too.

Direct stochastic synthesis and SAT-based neighborhood repair found
28-gate circuits missing one of the 76 boundary tests. Neither constitutes
a witness for the original target. Timed SAT runs are recorded as such.

## Additional bounds from the vertex–edge incidence graph of K4

The full optimum is between **23 and 29 gates**. The upper bound is
kernel-checked. The lower bound combines exhaustive C++ searches with the
following gate-elimination arguments. No unrestricted impossibility claim
for a 28-gate circuit is made.

Keep two lines from each pencil. Each chosen line has one private point
adjacent to that chosen line alone. Pin the four private points false one
at a time. Each point is still essential when pinned, since it has a
required incident pair. At least four gates disappear. The remaining
incidence graph has the four chosen lines as its four vertices and their
six pairwise intersections as its six edges. The free OR of the two pencil
hubs is the OR of a pair of opposite edge inputs. A 14-gate circuit for
this smaller graph has at most five repeated reads if it omits the helper,
or four if it reads the helper. The exhaustive searches excluded both
branches, including on a common subset of just twelve positive and eleven
negative tests. The known 15-gate star circuit succeeded as a positive
control. Thus the four-line block requires exactly 19 gates.

The computations are under the isomorphic point and line labelling in
`research/2026-11-28/L-meta-18878/`. The data are `tetra-hard-0.jobs` and
`tetra-hard-1.jobs`. See `tetra-hard-0.log` and `tetra-hard-1.log` for
the complete computations, and `tetra-sym-hard.log` for the separate
symmetry-reduced no-helper run (349 repeated-read states, 6,566,690
formula nodes). Full K4 negatives also give the same results. The earlier
high-dimensional direct balanced-four runs were superseded.

In a size-minimal circuit, there is a line whose false pin saves at least
two gates. Work with the live cone and remove duplicates, identities, and
constants. If a line is read twice it already gives the required saving.
If its sole reader is AND, this becomes false, so at least one consumer
also disappears. This AND cannot be the output since there are true pairs
on other lines. Otherwise every line would have exactly one reader, an OR.
Choose the earliest gate reading any line x. Its other operand h cannot be
another line y: one can turn on y and a point on x outside y, and the value
still changes when x is turned on. Hence h only depends on the points,
possibly through the given two-hub OR. If h is true on any singleton q,
take q together with any point incident to x, with all lines false.
The output is false, but turning x on makes it true while x OR h has stayed
true. This is impossible. Thus replacing x OR h by x preserves every
minimal positive assignment (one point on one line) and can only decrease
the output on false assignments. It preserves the full function and
contradicts minimality.

Pin such an expensive line first. Choose any opposite-pencil line and
pin their unique grid intersection false while the opposite line still
makes that point essential. Then pin the opposite line, which is still
essential. At least four gates disappear and the balanced-four problem
remains. Its lower bound 19 gives 23.

## One-sided preprocessing

A circuit that forms six signals from points, multiplies them separately
by their respective lines, and ORs the six results cannot reach 28.
At a fixed line i, its point signal is the OR of the four incident
points. Set every outside point true and every incident point false.
Trace the false signal back through both parents of each OR and any
one false parent of each AND. Every visited signal is false on that
assignment. Consequently its set of true point-singletons is contained
in line i. For each of the four incident singleton assignments, trace a
true path down the same certificate, choosing a true parent at OR and
the certificate parent at AND. These paths end at four different raw
points. Their union has at least three branching OR nodes. Each such
node accepts at least two different singletons, so it cannot occur in
the certificate of another line, as line intersections have size one.
The free two-hub OR is true on each chosen false assignment and cannot
occur in those certificates. Thus 18 point gates are necessary, in
addition to the six products and five final ORs.

All 2,503 feasible libraries of compatible outside-star ORs for the
three-plus-one four-star replacement were checked: 2,286 at repeated-read
budget at most one, 193 at budget two, 23 at budget three, and one at
budget four. Logs are `bases4a-01.log`, `bases4a-2.log`,
`orbit23-3.log`, and the direct three-plus-one certificate. The balanced
case also excludes 88 libraries at budget at most two. This concerns the
specified replacement family.

For supports up to 14 essential variables with one to three optional
covered edges, the candidate partial output was combined with an
optimally chosen star cover of the remaining edges. The search generated
19,431 subproblems with at most two repeated reads after the indicated
private-point grouping (`edge_jobs.py`, `partial_edges.cpp`). The
unlimited prefix excluded 18,750. On the remaining 681, a capped search
excluded 344 more and timed out on 337, with no solution. Its final log
is `research/2026-11-28/L-meta-18878/tail-fullgraph.log`. The older uncapped process
was stopped after this coverage of the whole list.

The finite tetrahedron computation also excluded the no-helper budget
without symmetry reduction on both the hard subset and full maximal
negative sets. The same-input positive control reconstructed a 15-gate
circuit with 2,804 repeated-read states (`tetra-control.log` in the
18878 private directory).

The possible improvement to a whole-circuit lower bound of 24 was
investigated by pinning five points after an expensive false line pin.
The proposed common core (five-line profile 31, point mask 125) has
eleven raw inputs; only one physical pencil hub survives, so the
helper collapses to this raw input in the full problem. The exact
search on 13 positive and 16 shared negative rows for a 16-gate
circuit reached its 140-second limit with no decision. Its data are
`five-125.jobs` and `five-125.sym` under L-meta-18878. The established
whole-circuit lower bound remains 23.
