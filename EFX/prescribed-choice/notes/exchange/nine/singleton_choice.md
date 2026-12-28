# Nine outside goods can prevent all three omissions at an envied singleton

Let $J$ be an incomplete offer for three positive generic additive
rows $h,k,n$, with $Q=M-J$. At a no-step Pareto maximum let
$T$ be the envied singleton and $h,k$ the endpoints.

**Sharp negative result.** Even for a pair $J$ and nine outside
goods, there need not be a partition of $Q$ into three slots
such that withholding **any** slot allows the endpoints to take
the other two, meeting every deletion test including those toward
$J$. The obstruction holds even when we permit **any** of the
three rows to take $J$, with a different recipient after each
omission. This is sharp in the number of outside goods for the
singleton case by the three-spare theorem (`notes/exchange/nine/three_spares.md`).

The obstruction concerns **one fixed partition** with $J$
prescribed as a slot. Separate complete offers still exist as in
the individual construction (`notes/exchange/nine/individual_three.md`). There is no
counterexample here to complete EFX for four agents.

## The instance and unique witness

Write $J=pq$ and $Q=udxyzv\ell gT$. Juxtaposition denotes a set.
Use these exact prices.

| Row | $u$ | $d$ | $x$ | $y$ | $z$ | $v$ | $\ell$ | $g$ | $T$ | $p$ | $q$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $h$ | 900 | 116 | 8 | 31 | 32 | 0.1 | 0.6 | 0.2 | 1000 | 900.4 | 0.1 |
| $k$ | 10 | 5 | 33 | 16 | 17 | 512 | 0.1 | 513 | 1000 | 980 | 0.1 |
| $n$ | 620 | 220 | 150 | 100 | 100 | 465 | 2 | 420 | 10 | 1000 | 0.1 |

For distinct subset sums, index the columns $j=0,\ldots,10$
in order starting at $u$. Replace each displayed price $a$
by $2048(10a)+2^j$. The perturbation of any subset totals
at most 2047, so all strict comparisons persist and distinct
subsets are distinguished modulo 2048.

The thresholds $b_i=\rho_i(J)$ are the prices of $p$.
There is a witness
$$
          h:u\ell,\qquad k:T,\qquad n:vdxyz,\qquad
                       \text{spare }g .
$$
Indeed all three payments strictly exceed their thresholds
and all opposing deletion prices. The only envy is $h$
toward $k$. We prove it is the **only** witness, including
partial assignments. Therefore $J$ is incomplete and this
maximum has no simultaneous endpoint step.

Without $T$, row $h$ needs $u$ and row $k$ needs
both $v,g$ to reach threshold. Consequently $T$ must go
to one endpoint, since $n$ cannot reach threshold even from
all remaining goods if the two endpoints take $u,vg$.

If $h$ takes $T$, then $k$ takes at least $vg$.
Thus $n$ needs $ud$ and at least two of $x,y,z$.
In particular her holding has a deletion worth at least
$h(udy)=1047$. Row $h$ can get at most $1032.6$
from $T$, one of those three goods and $\ell$, impossible.

So $k$ takes $T$, and $h$ takes $u$. Row $n$
needs $v$, since $n(dxyz\ell g)=992$.
Suppose first she does not take $g$. Then she needs all
of $vdxyz$. If $k$ also takes $g$, the deletion leaving
$T$ costs more than $h(u\ell)$. If $h$ takes $g$,
she also needs $\ell$ to meet threshold. But then
$n(ug)=1040>1035=n(vdxyz)$. Thus $g$ is spare and
$h$ needs $\ell$, giving exactly the displayed witness.

If $n$ takes $vg$, she needs a further good, so $k$
must cover $k(vg)=1025$. Thus $T$ has another good with
it, requiring $h$ to cover $h(T)=1000$. This forces
$d$ to $h$. To reach threshold $n$ now needs $x$ or
both $y,z$. With $x$ and at least one of $y,z$ given
to $n$, the maximum for $k$ is $1017.1<1025$.
With $y,z$ and no $x$ given to $n$, row $k$
gets at most $1033.1<1042=k(vgz)$, a deletion price
she must cover. Finally with $x$ and neither $y,z$
given to $n$, row $k$ needs both $y,z$. But then
$h(Tz)=1032>1016.6=h(ud\ell)$. This proves uniqueness.

## Excluding every common partition

For a proposed partition of $Q$, a row accepts a slot when
its price covers every one-good deletion of all four slots,
including $J$. We first exclude the endpoint condition with
thresholds only.

Each endpoint would have to accept at least two outside slots.
Since $i(Q-T)<2b_i$ for both endpoints $i$, the slot $C$
containing $T$ is one of them. After withholding $C$, let
the endpoints take $A,B$ respectively. Thus $A$ contains
$u$ and $B$ contains $vg$.

If $C=T$, then $B=vg$, since one extra good would expose
$k(vg)>k(T)$ as a deletion. But then $A$ has a deletion
worth at least $h(ud)=1016>h(T)$. Hence $C$ has another
good, forcing $A$ to cover $T$ and therefore contain $d$.
Only $x,y,z,\ell$ remain to be placed with $ud,vg,T$.

* If none of $x,y,z$ is in $C$, a private part with
  one of them exposes $ud$ or $vg$ as a subset of a
  deletion. Both designated prices exceed those of $T\ell$.
* If only $x$ of the three is in $C$, then $h(C)\le1008.6$
  forces $y,z$ both to $B$. But $k(vgz)=1042>1033.1\ge k(C)$
  is then a deletion price or lower bound on one.
* If only $y$ or only $z$ is in $C$, then $k(C)\le1017.1$
  forces both remaining goods to $A$. But then
  $\rho_h(A)\ge1047>1032.6\ge h(C)$.
* If $C$ contains $y,z$, the deletion retaining $Tz$
  costs $1032$ to $h$, while $h(A)\le1024.6$.
  If $C$ contains $x$ and just one of $y,z$, then
  deletions of $C$ cost at least $1031$ to $h$ and
  $1033$ to $k$. Both private parts would need one of
  the three goods, but only one remains.

These calculations allow $\ell$ in any part.

Now allow the recipient of $J$ to change. If neither endpoint
can take $J$, the preceding proof applies. If either can,
$C=T$ is forced, since $i(T)>i(J)$ at either endpoint
and a larger $C$ would expose $T$ as a deletion.
**Both** endpoints must then accept $T$. An endpoint
accepting $J$ prefers $T$, and one unable to take $J$
needs two outside choices, one of which must be $T$
by the same budget bound.

Withhold $T$. If an endpoint receives $J$, move her to
$T$ instead. All deletion tests persist since the four slots
are unchanged and her value strictly improves. This completes
$J$, impossible. Thus $n$ must take $J$, while $h,k$
take $A,B$. Both also accept $T$, giving the same
contradiction as for $C=T$ above. $\square$

## Exact replay

Run from EFX with standard Python.

~~~text
python -I -S -B notes/exchange/nine/singleton_choice.py
~~~

The [checker](singleton_choice.py) examines all $4^9=262144$
partial assignments, including every choice of spare set, and
all $3^9=19683$ ordered partitions with empty parts allowed.
It tests the endpoint bijections and, separately, all six
permutations of the remaining slots including $J$. It uses
integer sums and all one-good deletions. The [counts](singleton_choice.txt)
are identical before and after refinement.

| Acceptance test | 0 omissions | 1 omission | 2 omissions | 3 omissions |
| --- | ---: | ---: | ---: | ---: |
| Endpoints meeting thresholds | 13941 | 5484 | 258 | 0 |
| Endpoints also meeting $T$ | 14121 | 5394 | 168 | 0 |
| All rows with arbitrary recipient of $J$ | 17835 | 1752 | 96 | 0 |

The first two tests impose no deletion tests at $n$.
The last imposes all tests on the three recipients, with
no additional endpoint floors.
