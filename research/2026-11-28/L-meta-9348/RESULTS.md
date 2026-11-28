# L-meta-9348

The matrix has 336 zero entries. The 14 legal rectangles encoded in
`best-14-7104.txt` cover 334 of those entries. The omitted row/column pairs,
in the project's zero-based numbering, are (0, 9) and (9, 15). `Almost.lean`
gives the explicit rectangles, and proves this exact statement with Lean
kernel evaluation. The command below exited successfully. The checked
15-rectangle cover in L-meta-9351 remains the complete upper bound. The
checked L-meta-9338 excludes 12, leaving the general optimum in [13, 15].

    cd lean
    lake env lean ../research/2026-11-28/L-meta-9348/Almost.lean

## Search space

`rectangles.cpp` enumerates all subsets of the 21 rows, computes their
common zero columns, and closes again under compatible rows. It enumerates
25,235 nonempty maximal zero rectangles. Any legal nonempty rectangle is
contained in one of these. Of these, 168 have 6 rows and 6 columns.
`maximal.txt` stores row and column masks as pairs of decimal integers.
The `best-14-*.txt` files list zero-based indices into that file.
`certify.py` checks both legality and coverage of any proposed witness.

Two zero cells can share a rectangle exactly when both cross entries are
zero. A set of pairwise compatible cells induces a zero rectangle by
taking its distinct rows and distinct columns. Consequently the remaining
board can be covered by q rectangles exactly when its graph of incompatible
cells can be colored with q colors. `repair.cpp` and `vacancy.cpp` use this
equivalence for unrestricted completions after specified rectangles have
been retained.

For the 14 rectangles in `best-14-7104.txt`, all 3,432 choices of seven
retained rectangles were exhausted (`repair-big.log`), and none admits a
completion to a 14-cover. Keeping more rectangles is covered by this same
result. A complete cover must replace at least eight of this particular
witness's rectangles. For each of 33 near-covers, all choices retaining
9, 10, 11 or 12 rectangles were also tested allowing any one omission
(`vacancy7273.log`, 114,114 neighborhoods in total, zero cutoffs). None
admits a completion with at most one omitted zero. The four `vs653*.log`
files record 251,498 further neighborhoods across 38 starts, with 4,514
cutoffs and no candidate.

## Other searches

- `cover.cpp` searched directly over maximal rectangles by adjusting
  the selected set to repair uncovered cells. The 36 independent 14-slot
  runs found 17 two-omission candidates, 18 three-omission candidates and
  one seven-omission candidate. At every two-omission seed, the two missing
  cells were themselves incompatible.
- `partial.cpp` and `tabucol.cpp` search by recoloring the incompatibility
  graph, with partial colorings and full colorings, respectively.
- `cover_sat.py` encodes exact set cover over a candidate family.
  A run restricted to all 168 six-by-six rectangles hit its time limit.
- `rowsat.cpp` and `bitsat.cpp` use signed Boolean membership variables
  for the row codes and derive possible line codes from incidence. They
  search over neighborhoods with unspecified entire rows or individual
  memberships. `domains.cpp` searches across alternative maximal
  rectangles for every slot at the same time.
- `pool.py` produced 9,198 distinct configurations from the independent
  seeds, using incidence-preserving affine reindexings and dualities.
  `cross.cpp` searches unions of the rectangles from related seeds.
- `hrepair.cpp` holds some six-by-six rectangles and searches for
  arbitrary remaining rectangles via coloring, after mutating the held set.
- `cp.py` tried exact Boolean matrix factorization, an exact restricted
  set cover, and a factorization additionally constrained by maximal-rectangle
  shapes. The three timed runs retained two omissions, with objective
  lower bound zero.

Timed and conflict-limited runs do not prove the target impossible. There
is no completed 14-cover here.

The maximum clique of the incompatibility graph has size seven, by the
exhaustive branch-and-bound search in `clique.cpp` (18,188 nodes).
`hrepair.cpp` completed 220,000 mutated hyperoval-seed neighborhoods.
The 2,000 population-based recoloring runs in `tabucol.cpp` retained two
omissions, and 5,000 SAT neighborhoods with individual membership choices
in `bitsat.cpp` returned no one-omission or complete cover.

The 15,000 related-pool SAT recombinations all finished without a
one-omission or full witness. The additional `anchors.cpp` random
subrectangle tests were stopped after the logged checkpoint to turn CPU
over to the next leased unit. Each run enumerated all maximal rectangle
extensions of the fixed subrectangles before calling SAT. Neither the
cutoffs nor this sampled family determine the full optimum.
