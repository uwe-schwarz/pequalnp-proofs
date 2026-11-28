"""Emit the formula DP instance for the punctured three-by-four or four-by-four crown."""
from itertools import product
import sys

n = int(sys.argv[1])
assert n in (3, 4)
positive = []
negative = []
for i, j in product(range(n), range(4)):
    target = positive if i != j else negative
    target.append((1 << i) | (1 << (j + 4)))

print(len(positive), len(negative), 14)
for wire in (*range(n), *range(4, 8)):
    accepts = sum(((x >> wire) & 1) << j for j, x in enumerate(positive))
    rejects = sum((1 ^ ((x >> wire) & 1)) << j for j, x in enumerate(negative))
    print(accepts, rejects, wire)
