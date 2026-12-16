# The sum of the two largest deficits

**Research draft, 15 December 2026.** Use the [reduced pivot system](peeling.md) on $kr+1$ vertices with independence number at most $k$. In a specified color the single-support cliques $C_i$ all have fewer than $r$ vertices. Every remaining vertex is a double, seeing exactly two of the independent pivots. There are at most $r$ doubles. The use of a two-deficit lower bound is motivated by the [20,000 cutoff](https://github.com/Robby955/erdos-617-fixed-cases/tree/main/cutoff-20000) and the [cutoff ledger](https://teorth.github.io/optimizationproblems/constants/101a.html). This proof uses unequal thresholds at the largest deficit and at the rest.

Measure vertices in units of $r$ and unordered pairs in units of $r^2$. Let $d_i=1-\mu(C_i)$ and $\rho=1/r$. Order the $d_i$'s decreasingly. We have $d_i\ge\rho$ and $\sum d_i<1$.

**Claim.** For $r\ge1000$,
$$
                           d_1+d_2>0.235.
$$

## Preparing the rows

Let $W$ count the mass of nonedges in the selected color. For any vertex set $U$,
$$
                       W(U)\ge(1-\rho)(\mu(U)-1).
$$
For a double on indices $i,j$ missing masses $p,q$ in those cliques, all the missed members are joined across the two lists. Otherwise one could use the double and those two points together with the unaffected pivots. Using the preceding bound on the two cliques and then with the double included, we have
$$
 \frac{e(C_i,C_j)}{r^2}\le \rho(1-\rho)+(d_i-\rho)(d_j-\rho)\le \rho+d_i d_j,
 \qquad (p-\rho)(q-\rho)\le\rho^2+(d_i-\rho)(d_j-\rho)\le d_i d_j .
$$

Suppose the claim is false. Give the first row type 0 and all others type 1. Use $R=1/1000$. The certificate [pair.py](pair.py) checks cases with
$$
        b_*\le d_1\le D,\quad d_i\le a\ (i>1),\qquad
        b_0=D,\quad b_1=a .
$$
The first case takes $b_*=0,\ D=a=0.1175$. Otherwise take $b_*$ in steps of $0.0001$ from $0.1175$ through $0.2349$, with $D=b_*+0.0001$, $a=0.235-b_*$. This covers the assumed range. Below, $s,t$ are the types of **distinct** rows, so they cannot both be zero.

For each case the program constructs numbers $V_s,S_s,P_s$ with
$$
 (V_s-R)(V_t-R)\ge b_s b_t,\quad V_s>R,\quad S_s S_t\ge R+b_s b_t,
 \qquad 1\le P_s\le2,\quad P_s(1-V_s-P_s b_s/2-R)\ge1.
$$
Assign every double to a support where it misses at most $V_s$, possible by the product bound. For row $i$ of type $s$ let $X_i$ contain the assigned points, with $x_i=\mu(X_i)$. Put $B_i=C_i\cup X_i$. Applying the bound on $W$ to $C_i$ with any subset of $X_i$ of mass $y$ gives
$$
                y(1-V_s-y/2-\rho/2)\le(1-\rho)d_i.
$$
Taking the first $y$ above $P_s d_i$, if it exists, gives a contradiction since $y\le P_s b_s+\rho$. Thus $x_i\le P_s d_i\le X_s^*=P_s b_s$.

We also have $x_i\ge l_s$, where $l_1=0$ and $l_0=\max(0,b_*-(P_1-1)(1-b_*))$, since $\sum x_i=\rho+\sum d_i$.

## Credit for contacts

Here is the general row inequality we use. Suppose a row $B$ of mass $1+\delta$ has $M=W(B)$. Give every point $y$ outside the row a number $n(y)$ at most its mass of neighbors in $B$. Given $Q>0$, a discount $\xi$, and $\gamma=\xi-\delta\ge\rho$, suppose that
$$
                 M-(1-\rho)\delta \le 2Q(\gamma-\rho). \tag{1}
$$
Then
$$
 M\ge (1-\rho)\delta+\rho\sum_{y:\ n(y)\ge\xi+Q}(n(y)-\xi).
 \tag{2}
$$
Indeed enlarge the row with any set of eligible points, of mass $v$. The bound on $W$, counting all pairs among these points as possibly missing, gives
$$
 M-(1-\rho)\delta
       \ge \rho\sum_{\text{chosen }y}(n(y)-\delta)-v(v+\rho)/2.
$$
If the eligible mass exceeds $2\gamma-\rho$, choose a subset of mass $2\gamma-2\rho<v\le2\gamma-\rho$. The right side is at least $vQ$, impossible. Thus we can use all eligible points and obtain (2).

For a row of type $s$ the program uses
$$
 L_s=(1-b_s-S_s)/2,\qquad 0<Q_s\le L_s<1/2,\qquad \xi_s=L_s-Q_s.
$$
It checks $\xi_s\ge (P_s-1)b_s+R$, hence $\xi_s-x_i+d_i\ge\rho$. At both $y=l_s,X_s^*$ it verifies
$$
 2Q_s(\xi_s+b_s-y-R)\ge b_s-y(1-V_s-y/2-R/2).
$$
The difference is concave in $y$, and the inequality remains true if $b_s$ is reduced to $d_i$ because $2Q_s<1$. Taking $y=x_i$ proves (1) with $\delta=x_i-d_i$, using $M\le x_i V_s+x_i(x_i-\rho)/2$.

Apply (2) using just the mass of neighbors in $C_i$ as $n_i(y)$. A vertex outside this row with $n_i(y)\ge L_s$ receives credit $n_i(y)-\xi_s$ from this row. Write $F(y)$ for its total credit from rows other than its own. Mark it if positive.

## Paying for missing pairs

Each missing pair within a row $B_i$ has a marked endpoint. Indeed the supports of the two endpoints together include $i$ and one or two other indices. In the case of one such $j$, the endpoints must meet all of $C_j$ between them. In the case of two others $j,j'$, the members of their cliques avoiding both endpoints are completely joined across the two lists. Otherwise complete the missing pair to an independent $(k+1)$-set using the other pivots. By the cut bound and the choice of $S_t$, there is therefore some such $j$ of type $t$ where the two contact masses sum to at least $1-d_j-S_t\ge2L_t$. This gives the mark.

For a vertex $y\in B_i$ of row type $s$ let $A_y$ be the mass of its nonneighbors in $B_i$, excluding itself. Put $\sigma_0=Q_1,\ \sigma_1=\min(Q_0,Q_1)$. We show that a marked $y$ has $F(y)\ge A_y$. Otherwise $A_y>F(y)\ge\sigma_s$. The code checks $\sigma_s>X_s^*+R$, so $y$ must be a double. Its misses $p$ at the assigned clique have $p\ge A_y-X_s^*$. The contact mass at its other support $j$ of type $t$ is at most $L_t+\max(0,A_y-Q_t)$, since any credit there is at most $F(y)$. The product bound therefore requires
$$
 (A_y-X_s^*-R)
 \left(1-b_t-L_t-\max(0,A_y-Q_t)-R\right)
                       \le b_s b_t .
$$
Here if the second factor is negative the inequality holds trivially. On $\sigma_s\le A_y\le X_s^*+V_s$ the left side is concave, being the minimum of a linear function and a concave quadratic. The program checks the strict reverse at both endpoints whenever this interval has positive length, giving the contradiction.

Now $\sum_i W(B_i)\le \rho\sum_y F(y)$, by paying from a marked endpoint. But (2) summed over the rows gives at least $(1-\rho)\rho$ more, since $\sum_i(x_i-d_i)=\rho$. This proves the claim.

Run `python -B pair.py` to check the 1,176 intervals. All inequalities use rational arithmetic. Square roots rounded down with an integer square root serve only to find possible parameters, whose required inequalities are then checked directly.

