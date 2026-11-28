# Pricing one mixed AND by deleting the neighborhoods of a negative witness

Let `E` be the incidence relation, `d=q+1`, and `m=N d`. Suppose the circuit is exact, has size `s`, and has one cross AND `g`. Its operands are each a union of pure point-by-line products. Assume `g` is sound on all assignments, as holds when a live path from `g` to the output consists of ORs and identities. There is an equivalent no-cross circuit of size at most

` s + K,    K = 1 + 2d(d+1). `

For `q ≥ 199`, the private no-cross bound then gives both `m ≤ 3s` and `K ≤ floor(s/2)`. This is an amortized repair using a negative witness at one gate and an input restriction throughout the circuit. It does not give a constant additive gate count.

## Four endpoints characterize soundness

Write `Hit(A,X,Y)` for the assertion that `A` contains a pair in `X × Y`. A union of pure products has exactly this semantics for the relation `A` obtained by taking the union of the corresponding rectangles. Use `A,B` for the two operand relations. The conjunction is sound if and only if, for every `(u,v) ∈ A`, `(p,l) ∈ B`, at least one of

` (u,v), (u,l), (p,v), (p,l) `

belongs to `E`. Necessity follows by setting precisely the two point coordinates and the two line coordinates to true. For sufficiency, choose any witness from each operand. Coincident endpoints are allowed.

If `A ⊆ E`, bypass `g` by `A`. The circuit can only grow pointwise in value, and on any negative input `A` remains false, so exactness is preserved. A unary OR in the old gate slot preserves size and shrinks syntactic support. Otherwise fix `(u,v) ∈ A \ E`. The four-endpoint test gives the following containment of **every** false positive of the other operand:

` B \ E ⊆ (S(v) × Lines) ∪ (Points × Pencil(u)). `

In particular, all of `B` is safe on the induced graph obtained by deleting the points `S(v)` and the lines `Pencil(u)`. This conclusion applies on arbitrary inputs of the induced graph, by the `Hit` semantics of `B`.

## Constructing the circuit

1. Add one empty OR as a false wire. In the old circuit redirect reads of the deleted primary inputs to false. Replace `g` by a unary OR reading its original `B` operand. Renumber in topological order, preserving every originally invalid read as false (including an invalid output). The old circuit on the masked input computed exactly incidence on the induced graph. Bypassing the gate only increases its value. On every negative masked input, both the old gate and its replacement evaluate to false, so the output on these inputs is unchanged. Every surviving positive was already accepted. This proves exactness on the induced graph for every external assignment.
2. All surviving old operand supports can only shrink, by induction over wire order, including at the unary OR. Hence no old AND becomes cross. The only old cross AND has disappeared.
3. For each deleted vertex add its full incidence star using the original external inputs. A star of positive degree `t` requires `t−1` pure ORs for its neighbors, one opposite-side AND, and one OR into the current output, totaling `t+1` gates. Omit degree-zero stars. Thus all edges with a deleted endpoint are restored. Duplicate edges across two stars cause no problem. Every added term is sound on every input, so the resulting circuit computes the original function exactly.
4. The official axioms give maximum degree `d` on both sides. In fact the lines through a point `u` have pairwise disjoint sets `S(l) \ {u}` by thinness. Each has size `q`, and their union has size at most `N−1=q(q+1)`, giving the point degree bound. At most `2d` stars are needed. The result has size at most `s+K` and cross count zero.
5. The no-cross bound now gives `m ≤ 2(s+K)`. For `q ≥ 199`, `6K ≤ m` by expansion. It follows that `2K ≤ s`, hence `m ≤ 3s`. The additive bound also gives `m ≤ 2s+2+4(q+1)(q+2)`, which approaches the zero-cross lower bound as the order grows.

## Forcing the same witness works under arbitrary downstream gates

There is a second proof of the restriction step when `A` accepts a negative witness `(u,v)`. After deletion of the two neighborhoods, additionally set `u` and `v` to true internally. For any remaining input `(X,Y)`, all new candidate edges in `(X ∪ {u}) × (Y ∪ {v})` either are `(u,v)` or meet a deleted neighbor. Thus incidence is unchanged. Now `A` is identically true and `g` can be replaced by `B` even if gates downstream mask `g` on some inputs. External inputs to the restorative stars must stay unrestricted. One may compile constants away gate by gate, or count a second constant wire for this variant. This argument only requires the existence of a bounded negative witness for the operand being forced. It does not require a rectangle representation for the other operand.

## A counterexample to unconditional repair by two old wires

In a projective plane choose distinct points `u,w`, a line `t` through `u` missing `w`, and a line `v` missing `u`. Set `a=(u,v)` and `b=(w,t)`. For each line `l`, build the sound star wire `H_l = y_l AND OR_{p∈S(l)} x_p`. Construct operand `A` as an OR chain starting at the single product `a`, then adding all the `H_l` one at a time. Construct `B` the same way starting at `b`. The output is `A AND B`, the only cross AND. Its value is exactly incidence: all real edges occur in both operands, and if both contaminating products fire then `(u,t)` is an actual edge of the assignment.

Every chain wire is individually unsound, witnessed by its starting nonedge. Every nonempty pure input or pure OR is also unsound on its own. The only individually sound nonconstant predecessor wires available at the output are the `H_l`, each covering `d` atomic incidences. A sound replacement at the old slot by an OR of at most two old wires therefore loses at least `m−2d` true atoms. This example disproves an unconditional 24-exception two-wire claim even with exactly one mixed/mixed AND. Its size exceeds the small-size premise `2s < Nq` of `R_meta_4594_1`.

## Formalization status

`MixedPricing.lean` treats the two operand relations abstractly. It formalizes the four-endpoint equivalence, the neighborhood containment in its arbitrary-input form, the forcing identity, the point degree bound from the official axioms, and the arithmetic converting `m ≤ 2(s+K)` to the pricing conclusion. The circuit rewiring, its size count, and the example above are paper arguments.
