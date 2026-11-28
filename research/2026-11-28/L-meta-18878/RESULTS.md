# L-meta-18878

The 17-input monotone optimum on the specified 177 examples lies between
**23 and 29 gates**. The 29-gate circuit and the finite-domain
characterization have private Lean proofs. The lower bound uses exhaustive
finite C++ computations and gate-elimination arguments. Neither of the
Lean files is a proof of the requested 28-gate theorem.

## Domain and checked construction

`instance.py` decodes the official 24 positive masks and 153 packed
negative masks. The 153 negative assignments are mutually incomparable.
Over all 131,072 assignments, the complement of their downward closure
has exactly 56 minimal elements: the 24 required incidence pairs, the
two three-line pencils, the 24 triples of points on one selected line,
and the six perfect matchings among the nine grid points.
`Domain.lean` certifies disjointness and exhaustiveness via two bitsets
of 131,072 entries. In particular, all singletons and all nonedge pairs
are forced false. A line with two nonincident points is also forced false.

`Upper29.lean` evaluates the ordinary six line stars and ORs their
outputs, proving the original statement with just its bound changed
to 29. It passed the Lean kernel on all 177 specified assignments.
`Domain-check.log` and `Upper29-check.log` are intentionally empty after
their successful checks.

## Lower bounds

Pinning a primary input false saves at least one gate while that input
remains essential. Constants, missing wires, unary gates, duplicate
operands, and dead nodes can first be normalized away in a minimal
circuit. The targets have distinct incomparable neighborhoods on both
sides. All graphs obtained below admit the usual incident-pair
witnesses for essentiality. False tests project under pinning: any
projection below an official false test must remain false.

The prescribed line sets consist of two pencils of three lines. Points
are the two pencil hubs and the nine cross-pencil grid intersections.
For two or three surviving lines, pin all but one raw point from each
group having the same restricted line neighborhood. `pinning.py`
projects the actual negative tests for each retained choice; it does
not assume arbitrary circuits treat different representatives equally.
`pin2.log` excludes all 44 representative configurations tested. The
two- and three-line blocks have exact size 9 and 14. With three lines
from one pencil and one from the other, choose the representative
mask 1910 on the eleven-point side. Twelve primary inputs remain.
The 13 true and ten graph-maximal false tests in `hard-39-4.jobs`
exclude 15 gates without any search cutoff (`hard39e4.log`). Three
compulsory point pins give the exact four-line bound of 19.

For two lines from each pencil, pin their four private degree-one
points false. The four surviving lines and six pairwise intersection
points form the vertex–edge incidence graph of K4. The 12 positive
and 11 retained maximal negative tests are shared by this finite problem
and the exact graph in L-meta-17641. The ten variables are essential.
`tetra-hard-0.log` completely excludes 14 gates without a helper.
`tetra-sym-hard.log` independently gives the exclusion with S4
canonicalization, using 349 repeated-read states and 6,566,690 formula
nodes. For the other unit the optional OR of the two hub points is an
OR of opposite tetrahedron edges. `tetra-hard-1.log` excludes the case
where the helper is used as an eleventh input. The same searches using
all twelve graph-maximal false tests also terminated. The known
15-gate positive control succeeds (`tetra-control.log`). Consequently
the balanced four-line problem also has exact size 19.

A minimal circuit must have at least one line input whose false pin saves
two or more gates. Otherwise all six line inputs would have a unique OR
reader, since a unique AND reader becomes constant and deletes a
further gate, and cannot itself be the output. Choose the earliest
gate reading a line x. Its other operand cannot be another line y:
with y on and a point on x outside y, the value changes when x is
turned on. Its other operand h therefore depends only on points.
If h accepted singleton q, turn on q and any point p incident to x.
This point-only singleton or pair is forced false, but adding line x
forces a true output even though its sole reader x OR h stays true.
Thus h is false on all point singletons. Delete this OR and substitute
x: every required positive test has one point and is preserved, and
all false tests are preserved by monotonicity. This contradicts
minimality.

Now pin the expensive line false. Choose any opposite-pencil line and
pin their unique intersection point while it is still essential to the
opposite line. Then pin the opposite line. These three pins cost at least
four gates and leave the balanced block, proving the lower bound 23.

## The six point signals

The architecture under investigation forms six signals from the points,
ANDs each signal with its corresponding line, and ORs them. A 28-gate
construction would have a budget of 17 gates for the six point signals.
For a particular line i, its signal must accept every incident point
singleton and must reject every set of one or two outside points.
If at most one AND lies on any point input-to-output path, trace down
the terminal ORs. At an AND the two operands are pure ORs. If each
operand accepted an outside point singleton, the pair of these points
would make the AND true on a forbidden outside pair. One pure operand
therefore has support entirely inside row i. Trace that child for every
required singleton, and choose a true child at every OR. The four distinct
singleton paths require at least three branching ORs whose actual true
singleton supports lie in this row and contain at least two of its points.
Such an OR cannot serve two rows since rows intersect in exactly one point.
Thus any improving point network must contain nested ANDs.

Holding four star trees fixed and giving the two modified outputs
access to every OR in the fixed trees cannot save a gate. Each supplied
OR carries at most one required singleton for either modified row,
so each row still needs three ORs branching for different required
singletons. The two processors have at most five gates. At least two
are ANDs, hence exactly three are ORs and all three must feed both
outputs. After the last OR, both row outputs are reached using only
ANDs. The two different, incomparable singleton supports require two
incomparable downstream AND gates. They exhaust the AND budget and
cannot provide the necessary nested ANDs.

For three modified rows, `smallpoint.py` makes even every OR-subset of
any fixed star available for free, independently of mutual compatibility.
All transitive gate wirings are allowed; commutative operands and gates
with disjoint dependencies are canonically ordered by maximum predecessor.
The circuit uses eight gates; shorter candidates can be padded by ORing a
row output with one of its required singleton input points. At least two
ANDs are required by the preceding lemma. All six CaDiCaL runs for the
two row symmetry types (3+0 and 2+1) returned UNSAT, including the
singleton-only relaxations. See `small-7-*.log` and `small-35-*.log`.
Both known nine-gate positive controls satisfied the same encoding when
the necessary-for-improvement AND count was removed, and direct evaluation
validated all their point tests (`control-fixed-7.log`,
`control-fixed-35.log`). Any point-processor improvement therefore has
to change at least four rows together.

## Construction attempts

`search.cpp` explored direct 28-gate DAGs on all 177 tests and reached
one missed positive. `weighted.cpp` explored five additional weightings
on phi; no exact candidate appeared. `lns.cpp` ran 1,800 SAT-based
neighborhood repairs. `point_sat.cpp` tested 4,000 repairs of the
17-gate point processor. The better whole-network and point-only
near misses are retained as plain gate lists. Solver timeouts establish
no lower bound.

Both a simulated search and a SAT-based repair search explored arbitrary
17-gate point networks, reaching one erroneous singleton. The 3+1
four-row point-processor case was also excluded at eleven gates on the
singleton relaxation (`small-39-91.log`). Initial runs on the balanced
four-row and five-row cases timed out.

A successful minimal 17-gate point processor needs at least three ANDs.
With two they must be nested. The last AND G feeds only ORs. If it accepts
no singleton, drop it; if it accepts exactly singleton q, replace it by
the raw point q. This preserves required singleton positives and only
decreases the circuit, reducing to the one-AND case already excluded.
Otherwise G accepts at least two point singletons. Every downstream
output contains them both, so only one row i can depend on G. Each of
the other five rows then has AND depth at most one, and needs three
distinct branching ORs with singleton supports inside its own row.
These 15 outputs, and the raw points, each represent at most one needed
singleton from row i. Even if the 15 signals are offered as free sources,
row i needs at least three additional gates to combine four different
required singletons. In a minimal point processor the singleton supports
at the two inputs of every OR are also incomparable: otherwise the child
having the larger singleton support can replace the OR. This preserves
all required singleton positives and only lowers the outputs elsewhere.

The induced-support search tried 235 whole supported-edge subsets with
at most three extra reads: 199 were excluded and 36 reached the local
time cutoff. Allowing up to three optional required edges and at most
two extra reads gave 5,746 instances. The initial 5,250 excluded without
cutoff. Of the remaining 496, 274 excluded and 222 reached the time
cutoff. No positive outcome occurred. All instances have enough budget
left for a star cover of the unhandled incidence edges. These enumerations
are construction searches, with OR-compressed private inputs and only the
specified support families.

The strengthened four-row searches returned UNSAT on both symmetry
types, on the singleton relaxation alone and with twelve additional
point-mask tests. The positive control for the balanced four-row
topology passed (`strong-control15.log`), and the case-by-case
outcomes are in `strong-15-*.log` and `strong-39-*.log`. For each
nontrivial subset D of the four required singletons, trace true paths
from the output for D. A path through an AND follows one common child.
At an OR continue through one child if it already covers all labels
being traced; otherwise distribute the labels. Any branching OR needs
a left-exclusive and right-exclusive singleton of D. The first such
OR accepts all of D, and at least |D|−1 branching OR nodes are needed
to reach the distinct point sources. These are necessary constraints
added by `smallstrong.py`. Consequently at least five of the six rows
must change in a 17-gate point processor.

In a five-row search each affected row can own at most two computed
gates whose singleton supports have size at least two and are contained
in that row. Otherwise replace three such gates everywhere by the pure
ORs of their true singletons, granted by a newly fixed star. On point
singletons the replacements are exact. At other inputs they can only
decrease the outputs by monotonicity, preserving false tests. This would
solve the four-row case with eleven gates. In a full six-row search at
most one row can own three such gates, by fixing two disjoint collections
of three signals and invoking the same exclusion. `pointprivate.py`
implements these constraints. Each output, including any computed signal
valued at a true singleton, lies pointwise above its singleton disjunction.

The possible improvement to a whole-circuit lower bound of 24 was
investigated by pinning five points after an expensive false line pin.
The proposed common core (five-line profile 31, point mask 125) has
eleven raw inputs; only one physical pencil hub survives, so the
helper collapses to this raw input in the full problem. The exact
search on 13 positive and 16 shared negative rows for a 16-gate
circuit reached its 140-second limit with no decision. Its data are
`five-125.jobs` and `five-125.sym` under L-meta-18878. The established
whole-circuit lower bound remains 23.

The final five-row and six-row searches, including the normalization and
private-support constraints, reached their stated time limits. The six
last phi workers each terminated after the first 150-second SAT attempt
(`private-31-*.log` and `private-63-*.log`). No 28-gate witness was
found. The local and phi jobs were all finished at 2026-11-28T16:49Z.
