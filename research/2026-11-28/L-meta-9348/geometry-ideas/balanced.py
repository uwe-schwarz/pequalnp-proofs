from itertools import combinations
from functools import reduce
from operator import or_

from witt import columns, full, hyper, rows

print(len(hyper))
for points, exterior in hyper:
    print(points, exterior)
dual = [(exterior, points) for points, exterior in hyper]
for rectangles, targets in [(hyper, rows), (dual, columns)]:
    for i, incident in enumerate(targets):
        eligible = [(j, y) for j, (x, y) in enumerate(rectangles) if x >> i & 1]
        assert len(eligible) == 48
        options = [
            tuple(j for j, _ in group) for group in combinations(eligible, 4)
            if reduce(or_, (y for _, y in group)) == full ^ incident
        ]
        assert len(options) == 7320
        assert set(j for group in options for j in group) == {j for j, _ in eligible}
        print(len(options))
        for group in options:
            print(*group)
