from collections import Counter

from witt import full, hyper, rows

# Intersect complements of arbitrary sets of rows to obtain every closed column side.
intersections = {full}
for row in rows:
    intersections |= {side & (full ^ row) for side in intersections}

areas = Counter()
largest = set()
for side in intersections - {0}:
    points = sum(1 << i for i, row in enumerate(rows) if not row & side)
    if points:
        area = points.bit_count() * side.bit_count()
        areas[area] += 1
        if area > 28:
            largest.add((points, side))
assert largest == set(hyper)
assert sum(areas.values()) == 25235
print(sorted(areas.items()))
