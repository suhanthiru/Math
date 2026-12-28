# Two envied goods and ten outside, a direct proof

Use the prices of [the exact example](../../../research/ten_no_partition.py),
divided by ten before perturbation. Write $T=ab,\ J=pq$
and $Q=udxyzv\ell gab$. Strings denote sets.

| Row | $u$ | $d$ | $x$ | $y$ | $z$ | $v$ | $\ell$ | $g$ | $a$ | $b$ | $p$ | $q$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $h$ | 900 | 116 | 8 | 31 | 32 | 0.1 | 0.6 | 0.2 | 500 | 500 | 900.4 | 0.1 |
| $k$ | 10 | 5 | 33 | 16 | 17 | 575 | 0.1 | 450 | 500 | 500 | 980 | 0.1 |
| $n$ | 620 | 220 | 150 | 100 | 100 | 465 | 2 | 420 | 2.3 | 2.7 | 1000 | 0.1 |

The generic prices are $4096(10r)+2^j$ for table price $r$
in column $j=0,\ldots,11$, beginning at $u$. Each perturbation
of a subset is at most 4095, so strict comparisons persist. The
subset sums are distinguished by their residues modulo 4096.
All exclusions below use strict comparisons in the displayed
table and therefore apply also to the generic prices.

## The unique witness

Every payment must reach its row's threshold $b_i=i(p)$
toward $J$. If $h$ does not get $u$, she needs both
$a,b$, since $500+116+8+31+32+0.1+0.6+0.2<900.4$.
Then $k$ needs $vg$, since without the two goods of $T$
all goods of $Q-vg-T$ together cost $81.1$ in that row.

In this case $n$ needs $ud$ and at least two of $x,y,z$.
A deletion of her payment therefore costs at least $1047$
at $h$, more than the maximum $1032.6$ that $h$
can have from $T$, one of those three goods and $\ell$.
Hence $h$ gets $u$.

Now $n$ needs $v$, since $n(Q-uv)=997$.
Thus $k$ must get both $a,b$. If $g$ goes to $n$,
one of $a,b$ together with the entire residual $Q-vg-T$
does not suffice for $k$. If $g$ does not go to $n$,
she needs $vdxyz$ even allowing both $a,b$ and $\ell$.
Then $k$ could get at most $500+450+0.1$ without both
goods of $T$.

If $n$ does not get $g$, giving $g$ to $k$ would
require $h$ to cover $T$ from at most $u\ell$. Giving
$g$ to $h$ requires her also to receive $\ell$. Then
$n(ug)=1040>1035=n(vdxyz)$. Hence $g$ is spare and
$h$ must take $\ell$.

It remains to exclude $vg$ going to $n$. She needs another
good, so $k$ must cover $k(vg)=1025$. This requires another
good with $T$, forcing $h$ to cover $T$ and hence to take
$d$. Row $n$ now needs $x$ or both $y,z$.

* With $x$ and at least one of $y,z$ at $n$, the maximum
  $1017.1$ for $k$ is insufficient.
* With $y,z$ but no $x$ at $n$, the maximum $1033.1$
  for $k$ falls below the required $k(vgz)=1042$.
* With $x$ and neither $y,z$ at $n$, row $k$ needs
  both $y,z$. Then $h(Tz)=1032>1016.6=h(ud\ell)$.

The only remaining assignment
$$
               h:u\ell,\quad k:T,\quad n:vdxyz,\quad
                       \text{spare }g
$$
passes all deletion tests strictly. Its only envy is $h$
toward $k$, and $h(u\ell)<h(T)$. This proves that
$J$ is incomplete with a unique maximum and no endpoint step.

## Which rows can each have two choices?

For a partition of $Q$ into three slots call an outside slot
acceptable to a row if it pays at least her threshold and
covers every deletion of every outside slot. We show that
**no two rows can each accept two outside slots** in one
partition. In particular it is impossible to withhold any
outside slot and match all three rows to the remaining two
slots and $J$, even allowing the recipient of $J$ to
change. Indeed, in the graph of acceptable
outside choices, any two rows would have at least two neighbors,
since removing their only outside neighbor leaves only $J$
for both. The three rows together must have all three outside
neighbors since each outside slot must be used after another
slot is withheld. A perfect matching would completely witness
$J$, impossible. By Hall's theorem some row has no outside
neighbor. She always gets $J$, so **both** remaining rows
must have at least two outside choices.

### The two endpoints

Two choices at $h$ force the two goods of $T$ together in
one acceptable slot $C$ and $u$ in another. Two choices
at $k$ each need at least two of $v,g,a,b$, since the
remaining prices total only $81.1$ at $k$. Thus $k$
also accepts $C$, and $vg$ belong together in her other
choice.

If $u$ and $vg$ lie in different slots, the
[singleton partition argument](singleton_choice.md#excluding-every-common-partition)
applies. Explicitly, $C=T$ would force $vg$ to be alone
since $k(vg)>k(T)$. The slot with $u$ then exposes $ud$
as part of a deletion, above $h(T)$. Otherwise the slot with
$u$ needs $d$ to cover $T$. Only $x,y,z,\ell$
remain to be placed on $ud,vg,T$.

* If none of $x,y,z$ joins $T$, some private part exposes
  $ud$ or $vg$ in a deletion exceeding the owner's price of
  $T\ell$.
* If only $x$ joins $T$ among those three, then
  $h(C)\le1008.6$ forces $y,z$ both to join $vg$.
  But $k(vgz)=1042>1033.1\ge k(C)$.
* If only $y$ or only $z$ joins $T$ among those three,
  then $k(C)\le1017.1$ forces both remaining goods to join
  $ud$. This exposes a deletion of price at least $1047$
  at $h$, above $h(C)\le1032.6$.
* If $y,z$ both join $T$, the required $h(Tz)=1032$
  exceeds the maximum $1024.6$ for the $u$-slot. With
  $x$ and just one of $y,z$ in $C$, both private slots
  need the single remaining good to reach the respective
  deletion prices of at least $1031$ and $1033$.

Suppose instead $u,v,g$ are **together** in a slot $D$
accepted by both rows. Row $k$ must cover $vg$ from $C$,
so $C$ has an extra good. Thus $D$ must contain $d$
to cover $T$ at $h$. Now
$$
   k(C)\ge k(uvg)=1035,\qquad h(C)\ge h(ugd)=1016.2 .
$$
The first comparison forces $x$ into $C$, and the second
requires $y$ or $z$ there too. To cover the resulting
deletion price of at least $1031$ at $h$, $D$ needs
the other of $y,z$. If $D$ has $z$, then
$k(uvgz)=1052>1049.1\ge k(C)$. If $D$ has $y$, then
$k(uvgy)=1051>1050.1\ge k(C)$. Both prices are exposed
by deleting $d$. This rules out the two endpoints.

### Any pair including the bystander

Two acceptable outside slots at $n$ leave at most
$n(Q)-2000=82$ for the third. Thus the remaining slot
contains only goods from $T+\ell$. The slot containing
$u$ has to receive additional goods costing between $380$
and $462$. The only possibilities aside from goods in
$T+\ell$ are $g$ and $dyz$. Indeed $v$ costs $465$,
$g$ costs $420$ and cannot be supplemented by another
large good, and among subsets of $dxyz$ only $dyz$ has
price in $[373,462]$. The large goods of the two slots
therefore split as
$$
               ug\mid vdxyz \qquad\text{or}\qquad
               udyz\mid vgx .
$$
Their respective prices before adding small goods are $1040$
and $1035$ in both cases.

**Neither $a$ nor $b$ can join the $u$-slot.**
Otherwise the other large slot must cover a deletion price
of at least $1040$, while it gets at most $1035+2.7+2
=1039.7$.

For $h$ to have two choices, $T$ must be intact opposite
$u$, perhaps in the third slot. In the first split
$h(ug\ell)=900.8$, so $T$ cannot have another good
with it. But if $T$ is a slot alone, the payment $ug$
needs $\ell$ to reach threshold at $h$, exposing $1040$
at $n$ against just $1035$. In the second split the price
of any slot containing $T$ is at most
$h(Tvgx\ell)=1008.9$, below $h(udz)=1048$ exposed by
the $u$-slot.

Finally, for $k$ to have two choices in the first split, the
$u$-slot with $g$ would need a second member of $v,g,a,b$.
It has none. In the second split $vg$ are together, so $T$
must be intact in the third slot. Its maximum price $1000.1$
at $k$ cannot cover $k(vg)=1025$ exposed by the $v$-slot.
This proves all three exclusions. $\square$

## Only one exchange separates the individual offers

The same three sets work individually in this example and
in [the nine-outside example](singleton_choice.md). Put
$$
               A=udx\ell,\qquad B=vgy,\qquad C=Tz .
$$
They partition $Q$ and **all three are complete offers**.
The same bystander takes $J$ in each witness. The two
endpoint payments both strictly beat $T$, and all three
outside sets in each witness cost strictly less than $b_n$
in full at $n$.

| Offer | Payment to $h$ | Payment to $k$ | Payment to $n$ |
| --- | --- | --- | --- |
| $A$ | $C$ | $B$ | $J$ |
| $C$ | $A$ | $B$ | $J$ |
| $B$ | $udz\ell$ | $Tx$ | $J$ |

In the first two rows $h(A)=1024.6,\ h(C)=1032$, with
$\rho_h(A)=1024,\ \rho_h(C)=1000$, and $k(B)=1041$
covers all opposing deletions. In the third row
$h(udz\ell)=1048.6$ covers $T$ and $k(Tx)=1033$
covers $vg$. All opposite private parts are cheaper
than the respective thresholds and all outside prices at
$n$ are at most $992$. Thus the first partition supports
two choices immediately and exchanging $x,z$ between its
two other payments suffices for the third. No change in the
recipient of $J$, endpoint floors, or bystander price bound
is needed.

## Optional exact lower bound on the number of goods moved

For the generic versions of both examples, the exchange of
two goods is optimal in the following sense. Start with any
partition of $Q$ into three nonempty slots. After withholding
one of them one may move goods between the other two, then give
these two revised slots and $J$ to the three rows in any
order. Only the usual deletion tests are required. Count a
good as moved when it changes outside slot, with the order of
the two slots chosen to minimize the count.

**There is no starting partition allowing at most one moved
good for each of the three omissions.** This extra assertion
uses a finite count. The preceding hand proofs are independent
of it.

For an omitted set $x$ list both orientations $a,b$
of every split of $Q-x$ admitting one of the six assignments
of $a,b,J$. When the original unwithheld parts are $u,v$,
the distance to this split is the cardinality of the symmetric
difference of $a,u$. Each good changing either way is counted
once. Minimize this number over all valid orientations. A
partition with an empty list for any omission is discarded.
The following are the counts of unordered partitions by sorted
triple of minimum distances. There are no other finite triples.

| Distances | Nine outside | Ten outside |
| --- | ---: | ---: |
| $0,0,2$ | 4 | 6 |
| $0,0,3$ | 1 | 29 |
| $0,1,2$ | 2 | 14 |
| $0,2,2$ | 0 | 2 |
| $1,1,3$ | 4 | 4 |
| $2,2,2$ | 3 | 3 |

The complete check uses only standard Python. Item prices
in the input lists are ten times the unperturbed prices.

~~~python
from itertools import permutations, product
from collections import Counter
from functools import cache

def distances(rows):
    m = len(rows[0])-2
    Q, J = (1 << m)-1, 3 << m
    prices, demands = [], []
    for r in rows:
        v = [0]
        for j,x in enumerate(r):
            v.extend([y + (x << (m+2)) + (1 << j) for y in v])
        prices.append(v)
        demands.append([max((v[s ^ (1 << j)] for j in range(m+2)
                             if (s >> j) & 1), default=0) for s in range(len(v))])

    @cache
    def splits(x):
        # Nonempty parts are necessary at every assigned slot.
        r = Q-x
        a = (r-1) & r
        options = []
        while a:
            b = r-a
            if a < b:
                floors = [max(d[x], d[a], d[b], d[J]) for d in demands]
                if any(all(v[slot] >= f for v,slot,f in zip(prices,p,floors))
                       for p in permutations((a,b,J))):
                    options.extend((a,b))
            a = (a-1) & r
        return options

    counts = Counter()
    for labels in product(range(3), repeat=m):
        parts = [0,0,0]
        for j,t in enumerate(labels):
            parts[t] |= 1 << j
        x,y,z = parts
        if not 0 < x < y < z or not all(map(splits,parts)):
            continue
        costs = [min((a ^ u).bit_count() for a in splits(b))
                 for b,u in [(x,y),(y,z),(z,x)]]
        counts[tuple(sorted(costs))] += 1
    return dict(sorted(counts.items()))

print(distances([
    [9000,1160,80,310,320,1,6,2,10000,9004,1],
    [100,50,330,160,170,5120,1,5130,10000,9800,1],
    [6200,2200,1500,1000,1000,4650,20,4200,100,10000,1]]))
print(distances([
    [9000,1160,80,310,320,1,6,2,5000,5000,9004,1],
    [100,50,330,160,170,5750,1,4500,5000,5000,9800,1],
    [6200,2200,1500,1000,1000,4650,20,4200,23,27,10000,1]]))
~~~
