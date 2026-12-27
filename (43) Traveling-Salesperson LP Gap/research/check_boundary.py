from itertools import combinations
from collections import Counter

edges = [(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]
rows = ["110011 110011 121001 122110 210101 210121",
        "110011 110011 120110 121021 210101 212101"]
for row in rows:
    samples = [list(map(int,s)) for s in row.split()]
    assert list(map(sum,zip(*samples))) == [8,8,3,3,5,5]
    assert [c.count(2) for c in zip(*samples)] == [2,2,1,0,1,0]
    for x in samples:
        for start in (0,1):
            vertices = set(range(start,4))
            for size in range(1,len(vertices)):
                for side in combinations(vertices,size):
                    cut = sum(n for e,n in zip(edges,x)
                              if set(e)<=vertices and len(set(e)&set(side))==1)
                    assert cut > 0
                    if start == 0:
                        assert cut%2 == 0
    print(Counter(tuple(x[::2]) for x in samples))
