# Removing a bounded number of crossed AND gates

Let G be a bipartite incidence graph with maximum degree d on both sides and with distinct lines meeting in at most one point. Let a monotone circuit of size s with c crossed AND gates compute its incidence function on all assignments. The following restriction argument gives

    |E(G)| ≤ 2(s+2c) + 2c d².

Take the earliest crossed AND. In a prefix without crossed AND gates, a firing operand has a firing restriction with at most one selected point and at most one selected line (the checked smallWitnessBefore lemma). If both operands imply incidence on all assignments, bypass the AND by either operand: the new gate value dominates the old one everywhere and is false on every negative input; all true inputs remain true by monotonicity. This also handles gates with no path to the output.

Otherwise choose a negative assignment on which one operand fires and extract a small negative forcing pair (P,L), where either set may be empty. Pin P and L true, and pin all their graph neighbors false. The negative condition guarantees consistency. In the resulting subcube the chosen operand is identically true, so the AND may be bypassed by its other operand. Even if later gates are arbitrary, the two circuits agree on this entire subcube. The restriction of the incidence function is exactly the incidence function of the remaining induced graph. An incident edge involving one of the positively pinned vertices necessarily has its opposite endpoint removed. Thus the loss can be bounded purely by removing the neighbors. There are at most d removed points and d removed lines. The number of lost edges is at most 2d², including any double counting in this estimate.

In both cases the bypass can use a unary OR reading the retained operand. Its support is contained in the old gate's support, so the cross count drops strictly. To materialize pins one may prepend the two shared constant gates AND() and OR(), renumber every old non-input reference including forward or invalid references, and remap the output. The pinning operation preserves the monotone gate model and cannot increase any projected syntactic support or the cross count. The two extra gates may be paid again at every step. After at most c steps, the size is at most s+2c and the graph retains at least |E(G)|−2cd² edges. The checked zero-cross incidence labels of L-meta-4592 cover at most two remaining edges per gate, because the induced graph still has no four-cycle. This gives the displayed inequality, without requiring residual regularity.

## Projective planes

Write N = q²+q+1 and d = q+1. Each reduction disables at most d+1 line indices. A surviving line avoids every pinned point. Each pinned line removes at most one of its points, by the intersection axiom. Tracking both quantities throughout the actual circuit rewrites gives the kernel-checked bound

    (N−c(q+2))(q+1−c) ≤ 2(s+2c).

Both subtractions are truncated at zero. If 11c ≤ 2q, the left side retains at least two thirds of the original Nd incidences. Hence Nd ≤ 3s+6c. The split-star construction then meets the official budget of 3s+95c. For q=199, this proves the assigned conclusion through c=36.

## Counting the two-sided operands separately

Let b be the number of binary AND gates for which each operand has a point and a line in its syntactic support. Every such gate is crossed. The earliest crossed gate outside these b has a pure operand. If the pure operand accepts any negative assignment, its forcing restriction requires at most one selected vertex in total. If it accepts only positive assignments, it can replace the gate without any pins. At a gate counted by b, at most two selected vertices suffice. Both bypass and physical pinning shrink supports, and a bypass of a gate counted by b also decreases b. Induction gives

    |E| ≤ 2s+4c+(c+b)d².

For a plane, Nd = qd²+d, giving the same official conclusion when 3(c+b) ≤ q. In particular, q=199 and b=0 allows c=66. The weighted edge bound applies to every square bipartite graph with degree at most d on both sides and no four-cycle. The full assignment for arbitrary circuits remains open.

## Charging one incidence to each gate

For a pure point OR wire, take the least point whose singleton activates it. At a binary OR, label the gate by the least activated point of the union and the greater of the two children's least activated points. Every activated point other than the representative can be traced to a gate whose second label is that point. The other label uniquely determines the line through those two points. The same reasoning with points and lines reversed handles pure line wires. In a sound product, the pair of representatives belongs to the AND gate itself. These choices assign distinct gates to all incidences. Unused and forward reads are covered by the project's circuit semantics.

Consequently a circuit with zero crossed AND gates has at least |E| gates on every such graph. Iterating the restrictions with this bound gives both

    (N−c(q+2))(q+1−c) ≤ s+2c
    |E| ≤ s+2c+(c+b)d².

The first bound yields the official conclusion when 45c ≤ 19q. The second suffices when 3(c+b) ≤ 2q. At q=199 these ranges give c ≤ 84 for unrestricted gate types and c ≤ 132 if b=0. The improved constant comes entirely from the zero-cross counting argument. It also leaves the mixed binary OR gates available for a separate matching bound.

## Exact optimum with zero crossed AND gates

For a C₄-free graph, take any matching with k edges. An AND of a pure point OR and a pure line OR whose whole rectangle is sound accepts at most one of the k edges. As matching edges flow toward the output, each edge except the least is charged to a mixed binary OR in the output's sound subcircuit. The previous incidence argument uses none of these gates. The combined lower bound is |E|+k−1. In a plane, Hall's theorem gives a matching of size N by counting incidences from any family of lines to its union of points.

The direct circuit ORs each line's q+1 points, ANDs the result with its line input and ORs the N outputs. Its size hits the lower bound. Thus the zero-cross minimum is exactly N(q+1)+N−1 = (q+1)³ at every positive order q. At q=3 it is 64, at q=4 it is 125 and at q=199 it is 8,000,000. The zero-cross hypothesis matters throughout this exact result.

The standalone proof is in `SmallCrossStandalone.lean`. From the checkout's `lean` directory, run `lake env lean -j1 ../research/2026-11-28/L-meta-8433/SmallCrossStandalone.lean` after building the project's accepted modules `PEqualNP.Outside.L_meta_4592` and `PEqualNP.Outside.L_meta_7007`. The final declarations depend only on the standard Lean axioms listed by `#print axioms`.
