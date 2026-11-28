# Fourteen hyperoval rectangles cannot cover the complement of PG(2,4)

The 168 legal 6-by-6 rectangles have covering number at least 15. This excludes every binary point-code construction with at most 14 coordinates whose coordinate supports are hyperovals. Smaller column supports can always be enlarged to all exterior lines of the hyperoval. The unrestricted Boolean rank is still open at 14.

Any unrestricted cover with at most 14 rectangles must include a rectangle that cannot be extended to a 6-by-6 hyperoval rectangle. That rectangle has area at most **28**. Closing all common zero-column sets gives 25,235 maximal rectangles. Their area distribution is 147 of area 16, 7,560 of area 24, 10,080 of area 25, 2,240 of area 27, 5,040 of area 28, and precisely the 168 hyperoval rectangles of area 36.

## Geometric reductions

Write H for a six-point hyperoval and E(H) for its six exterior lines. Every line meets H in zero or two points. Conversely, a six-point set with six exterior lines is a hyperoval. Its 30 point-line incidences lie on at most 15 lines. The 15 pairs of points account for all coincidences only if each occupied line carries at most two points, since binom(k,2) ≥ k−1 with strict inequality for k ≥ 3. Enumerating six-point subsets of the supplied row masks gives 168 hyperovals.

A cover of size at most 14 can be padded to 14 distinct hyperoval rectangles. Let d(p) count the selected hyperovals containing p, and e(L) the selected hyperovals exterior to L. Each rectangle through p covers six of the 16 required columns, so d(p) ≥ 3. Total point degree is 84. The same bounds hold on the line side. The 0-or-2 intersection property gives the identity

    sum_{p on L} d(p) = 2(14 − e(L)).

If every point has degree four, every line has degree four. For each of the 42 point or line constraints there are 48 eligible hyperovals and exactly 7,320 four-element choices covering all 16 required entries. An exact consistency search fixes one local choice at a time, propagating selected and excluded hyperovals. It exhausted **212,041 nodes with no solution**.

Otherwise there are at least three degree-three points. To see this, let t be their number. Since the mean is four, there are at most t points above degree four. The set of points of odd degree is nonempty and meets every line evenly by the identity. Each of the five lines through an odd point must contain another odd point. Thus at least six points have odd degree and 2t ≥ 6.

## Exhausting the unbalanced case

At a degree-three point, enumerate all triples of hyperovals through the point whose exterior lines cover its 16 required columns. There are 96 triples per point. All 2,016 triples lie in one orbit under four explicit permutations checked to preserve the 21 projective lines. Fixing the first triple as an anchor leaves a verified subgroup of order 60. For two further degree-three points, enumerate every compatible pair of triples up to this subgroup. Compatibility requires that a rectangle through an anchored point belong to that point's triple. This leaves 116 cases, with possible redundant representatives.

For each case, select all rectangles named by the three triples and exclude every other rectangle through their three points. On the remaining uncovered cells branch on every available rectangle covering a cell with the fewest options. Branches partition completions by the first chosen candidate at that cell. Prune if the largest remaining individual coverage counts cannot sum to the uncovered board size within budget. This exact search exhausted **10,400 nodes across the 116 cases with no solution**. Neither search has a time or node cutoff.

## Reproduction

Run in this directory with Python 3 and a C++20 compiler. Keep assertions enabled. All incidence data are embedded in witt.py. The programs use integer operations and are independent of the Lean skeleton.

```sh
export PYTHONDONTWRITEBYTECODE=1
python areas.py
g++ -O3 -std=c++20 exact.cpp -o exact
python balanced.py | ./exact
g++ -O3 -std=c++20 finish.cpp -o finish
python anchors.py | ./finish
rm exact finish
```

These are computational exhaustive checks outside Lean.
