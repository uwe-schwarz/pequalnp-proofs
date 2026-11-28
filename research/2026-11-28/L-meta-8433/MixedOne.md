# One cross AND with a pure OR operand and a mixed operand

Let F(X,Y) assert that a selected point belongs to a selected line. Assume the circuit has at most s gates and exactly one cross AND, g. Suppose one operand of g is supported on points and the other has mixed support. The dual argument handles a line-supported operand. For the parameters of L-meta-8433, this case gives n(q+1) ≤ 3s. When the pure operand represents at least two points, the equivalent zero-cross circuit uses at most s+1 gates.

## Normalization and paths

A read past the current wire evaluates to false. Remove unreachable gates, replace missing reads with false, and propagate constants, unary gates and aliases. Keep an empty-output marker when this is convenient, so an OR losing one operand becomes an alias and an OR losing both becomes false. This annotation needs no new gates; a surviving output constant can use the slot of the gate that originally produced it. If a constant original input to g makes g removable, all surviving gates descend from old gates and have no larger syntactic supports. The circuit already reduces to the zero-cross case.

If normalization makes T point-only, the two-pure-operands argument applies. If it makes T line-only, g is already an ordinary point–line product and there are no cross ANDs. In the remaining live DAG, an AND with a mixed operand and any other nonempty-support operand is cross: the other operand reaches a point or a line, and the mixed operand reaches both. A mixed gate's support remains mixed along every forward path. Hence after g all surviving gates reached from g are ORs. Since g is live, it has an OR-only path to the output. Thus its value implies F on every input. The output has the form H ∨ g, where H is the function obtained by forcing the output of g to false.

We will edit some gates upstream of g. If a mixed upstream wire computes a function that is true on a negative input, then every path from that wire to the output goes through g. Indeed, a path avoiding g cannot encounter another cross AND; all its gates after the wire must therefore be ORs. The same negative input would be accepted at the output. This argument allows arbitrary fan-out, reconvergence, and common ancestors. In particular, editing such an unsafe mixed wire cannot change H. Pure ancestors can be shared freely; the construction below never edits them.

## What can reach the mixed operand

With all constants propagated, an AND before g with two nonempty operands must have one point-only and one line-only operand. Every pure wire is an OR of its raw variables. Write the distinguished point operand as OR(A). The mixed operand T is an OR of rectangular terms OR(B) ∧ OR(D), standalone pure point ORs, and standalone pure line ORs. To obtain these terms, follow ORs backward from T. Stop at a mixed AND or a pure input wire of a mixed OR. This is a description of the existing DAG. No formula is duplicated. Some pure operands may also feed rectangular terms, where they retain their original meaning.

No standalone point OR can occur: firing it together with a point of A would make g true on an input with no lines. A standalone line OR can contain only lines l such that A ⊆ S(l), by firing one selected point of A and the line l alone.

For an actual rectangle B × D entering T and each l ∈ D, we have

    A ⊆ S(l) or B ⊆ S(l).

If neither side were contained, choose a ∈ A and b ∈ B both off l. The negative input with points {a,b} and line {l} would fire g. The sets may overlap and a may equal b.

## In-place repair for |A| ≥ 2

Call l exceptional if A ⊆ S(l). There is at most one such line, since distinct lines share at most one point. Keep every safe rectangle B × D, where B ⊆ S(l) for all l ∈ D. For an unsafe rectangle, choose a bad line e ∈ D with B not contained in S(e). Then e is exceptional by the preceding alternative. If B is disjoint from A, drop the rectangle. It contributed no accepted singleton point–line pair of g.

If B meets A, choose a ∈ B ∩ A and b ∈ B outside S(e). These are distinct because A ⊆ S(e). Every nonexceptional l ∈ D contains B and therefore contains a and b. There is at most one such l. If it exists, replace this same rectangular AND gate with its old point operand OR(B) and the *raw wire* of l. Otherwise drop it. This needs no copy of any subtotal. The new rectangle is safe. The replaced or dropped gate was unsafe as a function, since it admitted a nonincident singleton pair, so it had no output path bypassing g.

Remove standalone line operands at their edges into mixed OR gates. Each affected mixed OR is unsafe because its standalone line operand can fire on an input containing no points. By the path argument it also has no output path avoiding g. Keep all other uses of the pure line wire, including any uses in safe rectangles or outside the ancestor cone. After these edits the value T' is an OR of safe rectangles and constant false. The outside contribution H is unchanged. For a singleton incidence (p,l) originally accepted by g with l nonexceptional, p belongs to A and to the point set of an actual rectangular term. The term was either kept or rewired to l. Thus T' accepts (p,l).

If the exceptional line e occurs in the original T, append a single AND with the *existing* OR(A) wire and raw e immediately before g. Write the original gate slot of g as the OR of T' and that new star. If no such line occurs, use T' alone, an alias if necessary. The extra star is globally safe and accepts every singleton previously caught by g on the exceptional line. Its two operands have opposite pure supports, so the new AND is not cross. The only other rewritten binary ANDs are safe rectangles with opposite pure operands. All other relevant descendants of g were already ORs. Missing original reads can still be represented by an invalid sentinel when topologically renumbering.

The resulting output is globally sound and retains every formerly accepted incident singleton pair from H or g. Monotonicity gives equality with F on every assignment. The new zero-cross circuit has at most s+1 gates. The checked zero-cross count gives n(q+1) ≤ 2s+2 ≤ 3s whenever s ≥ 2; the checked support lower bound implies this in the project unit.

## The singleton case

If A = {a}, remove g and replace it in its old slot by the full star at a. Compute the OR of all lines incident with a and AND it with input a. The number of new OR gates is at most deg(a)−1 when the degree is positive. An empty neighborhood gives constant false. The new star exclusively contributes genuine incidences and retains all singleton pairs formerly accepted by g. No edit to T or its ancestors is needed here. Although the replacement may introduce lines not in T, every descendant of g is already an OR; hence the new circuit has no cross gates. The original gate slot pays for the AND.

The verified degree argument in Support.lean gives deg(a) ≤ q+1, so the size is at most s+q. Since s ≥ 2n−1 and n=q²+q+1, we have 2q ≤ s. The zero-cross count yields n(q+1) ≤ 2s+2q ≤ 3s. In the dual case a line has degree q+1 directly.

## Pure-sided construction

For the two pure point operands in OneCross.md, deleting a disallowed input from an OR DAG preserves the OR of the remaining leaves. Every common ancestor has its entire label inside both operand sets. It can be reused unchanged when restricting either side. The two counts of exclusive OR gates are disjoint and omit g, which justifies the minimum-copy bound. Unlike the mixed case, a purely supported g may feed a later AND with an operand on the opposite side. Its replacement still causes no new cross AND because each affected descendant operand's support only shrinks. Unary OR and empty OR are legal in Monotone2, so splitting a shared gate or creating a new constant is unnecessary.

MixedOne.lean formalizes the local mixed-input AND criterion, the alternative for each line of a rectangle, uniqueness of the exceptional line, and the soundness, pair retention and wiring options of each repaired term. In a trimmed binary circuit, mixedPath proves propagation along any finite valid-read path avoiding the exceptional AND gate, and unsafeHasNoBypass proves that a mixed wire firing on a negative input has no such path to the output. The file passed Lean with no warnings or placeholders. The normalization and the full circuit replacement with its gate accounting remain paper arguments.
