# Circuit restrictions for L-meta-17420

Write U for the graph edges absent from the raw cross-pairs of all top gates, z for the count of centreless tops, j for the number of junk AND gates, o for the number of OR gates in orN minus lam, and c for the number of centred tops. The project defines orN as the OR gates not below the edge function. The project hypotheses include B = 2z+j+o = |U|+t, t≤2, j≥2, B<2|U| and circuit size at most 21.

Consequences.lean passed the Lean kernel. It proves |U|≥3, c+t≤6, every minimum vertex cover of the graph after removing U has size at most 6−t, o≥1, and z=0 implies o≥2. The proof combines the accepted accounting result L-meta-17747 with L-meta-17928 and L-meta-18392. At |U|=2 the budget forces z=0 and j+o≤3, which L-meta-17928 excludes. For larger U, L-meta-18392 supplies the two restrictions on o.

Three.lean also passed the Lean kernel. With exactly three edges in U, there are exactly two junk AND gates and at least four centred tops, and t is either 1 or 2. Neither junk gate lies in the cone of the other. The proof checked that any three vertices miss at least four of G11’s edges and combined that finite result with the accepted L-meta-5857 and L-meta-17253 theorems.

Common.lean passed the Lean kernel on 2026-11-28. It adds that both of those incomparable junk AND gates must feed a common top AND gate through its dependency cone. If no such common top existed, the accepted L-meta-1490 routing theorem would supply exactly the premises of L-meta-2264, which forces at least 22 gates. All three private corollaries were checked without proof placeholders.

The official target quantifies over every candidate circuit and vertex set. These are necessary conditions on candidate circuits; they leave cases of the target unresolved.
