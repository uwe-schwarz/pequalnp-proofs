from itertools import combinations
from functools import reduce
from operator import or_

rows = [1179809,262467,524934,1049868,2585,5170,10340,20680,41360,82720,165440,330880,661760,1323520,549889,1099778,102405,204810,409620,819240,1638480]
full = 2**21-1
columns = [sum(1<<i for i,x in enumerate(rows) if x>>j&1) for j in range(21)]
hyper = []
for points in combinations(range(21),6):
    x = sum(1<<i for i in points)
    if any((x&c).bit_count()>2 for c in columns):
        continue
    y = sum(1<<j for j,c in enumerate(columns) if not x&c)
    assert y.bit_count()==6
    hyper.append((x,y))
assert len(hyper)==168
classes = {tuple(j for j,(b,_) in enumerate(hyper) if (a&b).bit_count()%2==0) for a,_ in hyper}
assert len(classes)==3 and sorted(sum((list(s) for s in classes),[]))==list(range(168))

assert all(((rows[0] << i) | (rows[0] >> (21-i))) & full == row
           for i, row in enumerate(rows))
