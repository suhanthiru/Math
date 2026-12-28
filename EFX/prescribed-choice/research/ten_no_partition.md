# Ten outside goods and an envied pair can prevent a common partition

Let $J$ be a fixed offer to be tested by three rows. A witness consists of three disjoint payments outside $J$. Each row must cover every one-good deletion of both other payments and of $J$. A witness using the entire complement is complete. Write $Q=M-J$.

At nine outside goods, a nonsingleton envied holding (`research/choice9/flex3.md`) at a maximum without a simultaneous endpoint step guarantees one partition of $Q$ into three parts. After any part is withheld the other two parts and $J$ can be assigned to the three rows, covering every deletion of the other slots, including the withheld one. For an envied singleton the [nine-outside example](../notes/exchange/nine/singleton_choice.md) already precludes this.

**Theorem.** The nonsingleton guarantee fails at ten outside goods, even with strictly positive generic additive prices, a unique witness, and an envied pair. The failure persists when the recipient of $J$ can vary with the withheld part. In fact on **each partition of $Q$** at most one row finds two of its three parts acceptable. Here a part is acceptable if its price covers every one-good deletion from every other part and from $J$.

## Exact instance

Order the columns as follows. For column $j=0,\ldots,11$, replace each table entry $v$ by the integer $4096v+2^j$. Thus the table specifies all actual prices exactly. Every subset sum is distinct within its row by reduction modulo 4096.

| Row | $u$ | $d$ | $x$ | $y$ | $z$ | $v$ | $\ell$ | $g$ | $a$ | $b$ | $p$ | $q$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $h$ | 9000 | 1160 | 80 | 310 | 320 | 1 | 6 | 2 | 5000 | 5000 | 9004 | 1 |
| $k$ | 100 | 50 | 330 | 160 | 170 | 5750 | 1 | 4500 | 5000 | 5000 | 9800 | 1 |
| $n$ | 6200 | 2200 | 1500 | 1000 | 1000 | 4650 | 20 | 4200 | 23 | 27 | 10000 | 1 |

Take $J=pq$, writing juxtaposition for sets. Its unique witness is
$$
           h:u\ell,\quad k:ab,\quad n:dvxyz,\quad \text{spare }g .
$$
The own prices in this order are $36888641,40960768,42393662$, above the deletion thresholds $36881408,40141824,40961024$ respectively. The only envy is from $h$ to $k$. The unique witness is Pareto maximal and has no step, since a step would give both endpoints at least their own prices of $T=ab$ and one strictly more. Every outside singleton lies below the corresponding threshold in every row.

A [direct proof by price comparisons](../notes/exchange/nine/ten_hand.md) also gives a single exchange sufficient for the individually complete offers, and the exact minimum number of moved goods in a separate calculation.

## Finite proof

For each row $i$, let $\rho_i$ be the greatest one-good deletion price, with $\rho_i(\varnothing)=0$.

1. Enumerate $H\subseteq Q$, $K\subseteq Q-H$, $N\subseteq Q-H-K$. Keep just the assignments satisfying the three witness comparisons. Only the assignment displayed above survives.
2. In each row separately enumerate unordered pairs of distinct disjoint sets $U,V\subset Q$ with
$$
       \min\{i(U),i(V)\}\ge
             \max\{\rho_i(J),\rho_i(U),\rho_i(V)\}.
$$
Keep a pair if its smaller price also covers $\rho_i(Q-U-V)$. Record the resulting unordered partition $\{U,V,Q-U-V\}$.
3. The three lists of partitions are pairwise disjoint. Thus no two rows can each choose between two outside parts in a shared partition.

| Row | Initial pairs | Recorded partitions | With three nonempty parts |
|---|---:|---:|---:|
| $h$ | 140 | 140 | 138 |
| $k$ | 196 | 196 | 190 |
| $n$ | 16 | 16 | 14 |

To see why varying the recipient cannot help, form a bipartite graph between the three outside parts and the rows accepting each part. If all three omissions worked, any two parts could be assigned to different rows. Since there is no complete witness of $J$, the three parts cannot be matched simultaneously. Hall's theorem now forces their combined neighborhood to have exactly two rows. Each of these two must accept at least two parts, since omitting her only acceptable part would otherwise leave the other two with just one available row. This contradicts step 3. $\square$

The [first checker](ten_no_partition.py) implements the steps above with subset masks and exact integer arithmetic. The [independent checker](ten_no_partition_audit.py) uses named goods, enumerating all $4^{10}=1,048,576$ partial assignments and $3^{10}=59,049$ labeled partitions, including empty parts. It tries each matching separately. The counts allowing exactly zero, one, two or three outside omissions are $47037,11700,312,0$. It independently checks the stronger assertion row by row. See the [first log](../evidence/ten_no_partition.txt) and [second log](../evidence/ten_no_partition_audit.txt).

~~~text
python -I -S -B research/ten_no_partition.py
python -I -S -B research/ten_no_partition_audit.py
~~~

## How the original fairness problem survives

Three **individually** complete offers do partition $Q$. Their witnesses can redistribute the remaining goods.

| Offer | $h$ | $k$ | $n$ |
|---|---|---|---|
| $udy$ | $ab\ell z$ | $xvg$ | $pq$ |
| $zvg$ | $udy$ | $ab\ell x$ | $pq$ |
| $ab\ell x$ | $ud$ | $yzvg$ | $pq$ |

Furthermore splitting $J$ gives a single four-slot partition
$$
                  u\ell,\quad ab,\quad pg,\quad dvxyzq .
$$
Row $h$ accepts $u\ell,ab,pg$, row $k$ accepts $ab,pg$, and row $n$ accepts $pg,dvxyzq$. These sets admit a matching after any slot is withheld, as the independent checker also verifies. A fourth monotone chooser can take her favorite slot, giving complete EFX₀ for these three rows with **any** such fourth row. The obstruction is specific to keeping $J$ intact as a slot.
