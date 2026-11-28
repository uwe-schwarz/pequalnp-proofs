# A 60-line obstruction for projecting two pigeon pairs onto occupancy parities

Partition the pigeons into pairs A and B. Write s_j for the XOR of the two cells of A in hole j and t_j for the corresponding XOR of B. Consider the following specific proof layout.

* Each pair has a local derivation from its two row axioms and its three internal collision axioms. It exports arbitrary linear clauses over its own three parity bits.
* Each hole has a local derivation from its four cross-pair collision axioms. It exports arbitrary linear clauses over its two parity bits.
* The final derivation starts from the exports. The five local derivations share their exports with the final derivation. All reuse within each local derivation and within the final derivation is allowed. Intermediate local lines are private.

Here “over” permits any linear combination of the named bits as an equation support. Local intermediates and final inferences may use arbitrary forms. Count every input axiom, semantic weakening and exact binary resolvent as one line, as in ProofComplexityLin.lean. Any refutation in this layout costs at least **60 lines**.

## Exact one-hole gadget

Use a,b for the first pair and c,d for the second. Set s = a XOR b, t = c XOR d and T = (t = 0). The following is a ten-line derivation.

| Line | Clause | Justification |
|---:|---|---|
| 1 | ¬a ∨ ¬c | axiom |
| 2 | ¬a ∨ ¬d | axiom |
| 3 | ¬b ∨ ¬c | axiom |
| 4 | ¬b ∨ ¬d | axiom |
| 5 | ¬a ∨ T ∨ d | weaken 1 |
| 6 | ¬a ∨ T | resolve 5 and 2 on d |
| 7 | ¬b ∨ T ∨ d | weaken 3 |
| 8 | ¬b ∨ T | resolve 7 and 4 on d |
| 9 | (s = 0) ∨ T ∨ b | weaken 6 |
| 10 | (s = 0) ∨ T | resolve 9 and 8 on b |

When t = 1 and d = 0 we have c = 1, which verifies lines 5 and 7. When s = 1 and b = 0 we have a = 1, which verifies line 9. The three resolvents are exactly the respective unions after pivot deletion.

## Two lower-bound observations

1. A line requiring n distinct axioms has at least n − 1 binary ancestors, counting the line itself if binary. The ancestor graph is connected. Counting its edges gives the bound, even with sharing. Equality forces a tree after suppressing unary nodes.
2. Each nontrivial local export needs at least two weakening ancestors. For a proof with one weakening, regard the signs of every nonsingleton form (also the empty support) as the signs of an independent propositional atom. Before weakening, only ordinary clauses occur. After weakening, binary resolution is propositionally sound with these independent atoms. Fix the target's atoms to falsify all its literals. The local axioms are satisfiable, and each individual original variable can take either value among their models. All other form atoms are free. Hence if the weakened line W has any literal outside the target, some such propositional assignment satisfies W and all axioms and falsifies the target. This includes an opposite sign of a fixed target atom. Thus W must be a subclause of the target. Its source is an ordinary clause, nonempty by satisfiability. The target has a falsifying parity vector, and on its fiber each original cell takes both values (flip the two cells of a pair together, or vary an unrelated cell). Some honest assignment on that fiber therefore satisfies a literal of the source. This contradicts semantic weakening to W. With zero weakenings a nontrivial export cannot be produced either. A useful export means one with nonempty falsifier.

## Optimality of the cross-pair gadget

The three projected values 00, 01 and 10 are possible. Every useful cross-pair export therefore has precisely 11 as its falsifier in parity coordinates. On the four-variable plane F given by s = t = 1, the four points each violate a different one of the four cross axioms. Fix unrelated cells to zero. All four axioms are necessary, so at least three binary and two unary inferences are necessary.

Suppose five inferences suffice. There are then exactly three binary and two unary nodes, and the binary tree has four distinct leaves. At the final binary pivot, every point of F falsifies its resolvent, even if unary steps follow. On each value of the pivot, the corresponding parent is false. A pivot restricted to F is affine and gives either a 2+2 split or a constant. The constant case would require one proper subtree to cover all four distinct axiom violations. Each subtree must therefore cover two points and contain at least two leaves. The tree is balanced.

In each bottom subtree the two original clauses contain only negative signs and cannot resolve directly. Each subtree must spend a weakening before its binary merge. This uses both weakenings. Its other leaf enters that merge unchanged, so the resulting line retains at least one negative singleton from that leaf. The last pivot cannot erase negative singletons from both parents, since its erased signs are opposite. The required parity-only output contains no singleton. This excludes five inferences and proves optimality of the six-inference construction, also for alternative syntax expressing the same projected constraint.

## Cost of the pair exports

The exact projection for one pigeon pair is G = {110, 101, 011, 111}. Disjoint nonempty rows occupy at least two holes, and each listed vector can be realized by partitioning its support between the two pigeons. Write B = {000, 100, 010, 001} for the complement.

Use only exports actually needed by the top refutation, discarding tautologies. The exports of each pair must reject every vector in B. Otherwise give the opposite pair two holes outside the support of that vector. Both pairs then satisfy their exports and every hole satisfies all cross exports. Omitting a hole's exports likewise permits two weight-two vectors that overlap only at that hole. These parity vectors always lift to assignments to the original variables. Soundness rules out either omission.

The falsifier of a pair export is an affine subspace contained in B. The four points of B are affinely independent, so an export excludes at most two of them. Let k be the number of live pair exports in one module and I its number of live inferences. Then I + k ≥ 9, as follows.

* A two-point falsifier requires all five local axioms. It contains a singleton vector e_i. Removing one row axiom permits e_i by giving the remaining pigeon exactly hole i. Removing the collision in hole j permits 000 by putting both pigeons in j, and permits every e_i with i different from j by adding hole i to one row. Every two-point subset of B contains a point from this list of collision witnesses, for each j.
* A singleton falsifier requires at least four axioms. For e_i these include both rows and both collisions outside i, by the preceding witnesses. For 000 all three collisions are needed, and at least one row axiom is needed since both rows can otherwise be empty.
* If k = 2, both exports must exclude two points and together exclude B. Each requires four binary ancestors. If there were just four binary nodes in total, the latest would be an ancestor of both outputs, followed solely by weakenings on both paths. That line's affine falsifier would contain the preimages of all four points of B. Their affine hull is the whole space since B spans parity space affinely and each entire fiber is included. The line would be identically false, impossible from the satisfiable local axioms. Thus there are at least five binary nodes and two weakenings, so I ≥ 7.
* If k = 3, some export excludes two points, giving I ≥ 4 + 2. If k ≥ 4, every useful export needs at least four axioms, giving I ≥ 3 + 2. These yield the same inequality.

The bound covers parity changes of basis. For example two clauses suffice semantically to exclude B. One excludes {000,100} by requiring s₂ = 1 or s₃ = 1. The other excludes {010,001} by requiring s₁ = 1 or s₂ XOR s₃ = 0. The k = 2 argument charges the cost of producing these two complementary exclusions with shared intermediate lines.

## Total

All 22 original axioms are used. In each pair the need to reject every bad vector forces both rows and all three collisions by the witnesses above. Each hole needs its four cross axioms. The three hole modules cost at least 18 inferences. If the pairs export k_A and k_B lines, the top needs at least k_A + k_B + 3 − 1 binary nodes, by connectivity on its live input lines. Thus the total is at least

    22 + 18 + (I_A + k_A) + (I_B + k_B) + 2 ≥ 60.

This is a structural lower bound for the specified layout. Allowing a final inference to reuse a mixed original-cell and parity intermediate from a local gadget changes the layout.
