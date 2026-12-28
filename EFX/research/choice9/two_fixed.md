# When fewer choices make a fair split easier to repair

Four people divide twelve goods. A split passes EFX if each person values their own bundle at least as much as any other bundle after removing any one good from that other bundle. A choice for person four means the first three can pass these tests while leaving that bundle for the fourth. The fourth person still needs to pass their own tests.

Use these four base rows on goods 0 through 11 and give good $g$ of base price $a$ the actual price $16384a+2^g$.

~~~text
e    62   16  0   32   2   0   42   22    0   0   62    0
n    66   33  4   64   6   0    0   27   35   0   99    0
t    20   10  2   29   2   0   20   23   16   0    0   41
χ  1765 1599  1 1800 955 144 1560   37 1230 147 3365 1180
~~~

A bundle is encoded by adding the powers of two for its goods. Keep goods 9, 10 and 11 together as a group called J (mask 3584). There are 34,105 partitions into four nonempty bundles with this restriction. None gives all four people EFX. Ten give the fourth person three choices.

For each of the ten partitions with three successes, keep **any two slots** fixed and repartition the rest in every possible way into two nonempty slots. The resulting 1,649 distinct unordered partitions give 39,576 labeled assignments. **All fail EFX.** This rules out a particular repair strategy for these starting partitions.

## A successful transfer from two choices

Start instead with the slots $(3584,3,268,240)$. Only 3 and 240 can be withheld. Move good 9 from $J$ to 240. The resulting slots have the following acceptable sets at the known rows.

| Row | Acceptable masks |
|---|---|
| $e$ | 3, 752 |
| $n$ | 268, 3072 |
| $t$ | 268, 752 |

Every slot can now be withheld. For instance the chooser can take 3072, leaving $3,268,752$ to $e,n,t$ respectively. The transfer works because the fourth person can take their favorite bundle and the others can still meet every deletion test.

Run [the exact enumeration](two_fixed.py) from this directory with `python -I -S -B two_fixed.py`.