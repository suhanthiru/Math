# Paying for contacts using the actual set of triggers

**Research notes, 16 December 2026.** These estimates refine [the ranked argument](ranked.md). They give sufficient inequalities. The last part is designed to sharpen the estimate for one large target receiving demands from many other rows.

Use the normalization and assignment of [the ranked argument](ranked.md). Thus $\rho=1/r$, $G=1-\rho$, the private cliques are $C_i$ of mass $1-d_i$, and each double is assigned to one of its two pivots. Write $X_i$ for the set of doubles assigned to $i$ and $x_i$ for its mass. For each missing pair within $B_j=C_j\cup X_j$ select a single target $i\ne j$ as in (5) there. We can use a different threshold $S_{ij}$ for each target and source provided
$$
             S_{ij} S_{kj}\ge e(C_i,C_k)\qquad(i,j,k\text{ distinct}),
$$
where $e$ counts edge mass. Indeed the two other supports for a pair from $j$ are both different from $j$.

Fix a target $i$ and a source $j$. Write $d=d_i$, $a=d_j$, $S=S_{ij}$, and $n(z)$ for the mass of neighbors in $C_i$. The **triggers** here are the doubles in $X_j$ supported by $i,j$. Every pair from $j$ sent to $i$ has a trigger. Write $q$ for the mass a trigger $y$ misses in $C_i$, so $n(y)=1-d-q$, and $p$ for its missed mass in $C_j$. For the other endpoint $z$,
$$
 \begin{array}{c|c}
 z\text{ in the pair} &\text{necessary condition}\\ \hline
 C_j &n(z)\ge q\\
 X_j\text{ other than a trigger} & n(z)\ge q-S\\
 \text{trigger with miss }q' & q+q'\le1-d .
 \end{array}                                                     \tag{1}
$$
For the first and third lines all of $C_i$ has to be covered because there is no other support to replace.

## A bound using only the maximum degree

Let $X\ge x_j$ and let $P$ bound the first miss mass $p$ of any trigger. We first record a general charging lemma, independent of the missing-pair estimates. Suppose each point $z$ in $B_j$ has a nonnegative credit $c_z$. Suppose credit sums at the pairs from $j$ sent to $i$ are at least $X$ for the middle line of (1), and at least $X+P$ for the first and last lines. Then the integral of all credits on $B_j$ is at least the mass of these pairs.

To prove it let $u$ be the mass of triggers, positive unless there is nothing to prove. A point that is not a trigger has incident mass at most $u$, so pays fraction $\min(1,c_z/u)$ of each such pair incident with it. Put $g(t)=\min(1,\max(0,t/u))$. At a trigger of credit $c$, the remaining cost per unit mass for pairs with a nontrigger is at most
$$
       (X-u)(1-g(X-c))+P(1-g(X+P-c)).
$$
Let $H(c)$ be $c$ minus this expression. It is nonnegative. Indeed it suffices to check $0,X-u,X,X+P-u,X+P$ by piecewise linearity. At $X$ it is $u-P(1-g(P))\ge0$, at $X+P-u$ it is at least $P$, and at $X+P$ it equals $u$.

We claim $H(c)+H(c')\ge u$ whenever $c+c'\ge X+P$. This will pay for every pair between triggers by offering the fraction $H(c)/u$ from its endpoint of credit $c$. We give the detail because $H$ need not be monotone.

Put $A=X-u$, $B=X+P$. If either credit reaches $B$, that endpoint alone suffices. Otherwise take $t=B-c,\ s=B-c'$ and assume $t\ge s$. Then $s+t\le B$ and $H(c)=u-h(t)$, where
$$
          h(t)=t-A g(t-P)-P g(t).
$$
We show $h(t)+h(s)\le u$. If $t\ge P+u$ this follows from $h(t)=t-B+u$ and $h(s)\le s$. For $t\le u$, both arguments lie in $[0,u]$, on which
$$
           h(v)=v(1-P/u)-A(v-P)_+/u .
$$
When $A+P\le u$, their sum is at most $(1-(A+P)/u)B+2AP/u=u-(A^2+P^2)/u$. Otherwise each term is at most $u/4$, using the maximum at zero or $P$.

It remains that $u<t<P+u$. If $t\le P$ then $h(t)\le0$ and $h(s)\le u$ by nonnegativity of $H$. Otherwise $h(t)=(t-P)(1-A/u)$. For $A\ge u$ this is again nonpositive. Assume $A<u$. If $s\ge u$, then $h(s)\le0$ or the same formula gives $h(t)+h(s)\le X(1-A/u)\le u$. If $s\le A$, use $h(t)\le u-A$ and $h(s)\le s$. Finally, for $A<s<u$, the displayed formula for $h(s)$ gives $h(s)\le s(1-A/u)$, so the sum is at most $X(1-A/u)$. This completes the proof.

In particular, for credits $c_z=(n(z)-\xi)_+$, the sufficient condition is simply
$$
              1-d-2\xi\ge X+\max(S,P).                       \tag{2}
$$
There is no denominator depending on the split between the two kinds of missing pairs.

## A bound when the credit falls short

Write $M_{ij}$ for the mass of the pairs sent from $j$ to $i$. For $\xi\ge0$ we seek an upper bound $K_{ij}(\xi)\ge0$ for
$$
             M_{ij}-\int_{B_j}(n(z)-\xi)_+ .                  \tag{3}
$$
By (2) we may use zero in its range. For a more detailed bound, write
$$
       D=ad+\rho(1-a-d),\quad g=e(C_i,C_j),\quad X\ge x_j .
$$
Let $V$ bound how much any point of $X_j$ misses in $C_j$. Use the ratio rule of [the ranked argument](ranked.md), with ratio $s=V_j/V_i$ for a trigger, so
$$
 0\le q\le G-d,\qquad 0\le p\le\min(V,sq,G-q),\qquad pq\le g\le D .
$$

Let $u$ be the mass of the triggers. When $u=0$ there is nothing to bound. For each $0<u\le X$ choose a number $\lambda\ge0$. For a possible trigger define
$$
\begin{aligned}
 U(q,p)&=(1-d-q-\xi)_+
 +\lambda\left(G-p-q-u/4+\frac{pq-D}{u}\right),\\
 r_0(t)&=(t-\xi)_++\lambda(t+d-\rho-V-(X+u)/2)_+,\\
 H(q,p)&=U(q,p)-p\left(1-\frac{(q-\xi)_+}{u}\right)_+
                -(X-u)\left(1-\frac{r_0((q-S)_+)}u\right)_+ .
\end{aligned}                                                   \tag{4}
$$
Here $r_0(t)$ is a function, unrelated to the integer number of colors. It suffices that for all permitted arguments
$$
 \begin{aligned}
     H(q,p)+K_{ij}(\xi)/u&\ge0,\\
     H(q,p)+H(q',p')+2K_{ij}(\xi)/u&\ge u\quad (q+q'\le1-d).
 \end{aligned}                                                  \tag{5}
$$

To see this, let $Y$ be the trigger set and $Z$ any subset of the nontriggers of $X_j$, of mass $v$. The missing mass on $Y$ is at most $u^2/4$, since three independent triggers would extend with the other pivots, so Mantel applies. The missing mass on $Y\cup Z$ is at most
$$
                 u^2/4+uv+v^2/2\le u^2/4+v(X+u)/2 .
$$
On $C_i\cup C_j\cup Y\cup Z$ the general missing-pair inequality gives
$$
 \int_Y(G-p-q)+\int_Z(n(z)+d-\rho-V)\le D-g+u^2/4+v(X+u)/2.
$$
This follows by counting the pairs between $C_i,C_j$ and then the missed mass of each adjoined point in these two cliques. Select $Z$ where $n(z)+d-\rho-V>(X+u)/2$, and use $\int_Y pq\le ug$. Thus
$$
       \int_Y U(q,p)+\int_{X_j\setminus Y} r_0(n(z))
             \le\int_{X_j}(n(z)-\xi)_+ .                      \tag{6}
$$
Some effective credits in (6) could be negative, but (5) ensures that after adding $K_{ij}(\xi)/u$ to each trigger the effective credits are sufficient.

Points of $C_j$ use their ordinary credits $(n-\xi)_+$ and points of $X_j\setminus Y$ use $r_0(n)$. Each pays its credit divided by $u$ toward each incident pair, capped at one. The two terms subtracted in $H$ bound all remaining payments for such pairs at a trigger by (1). Now (5) guarantees nonnegative remaining credits on triggers and enough for all pairs between triggers, using the fractional payments in the previous proof. Integration and (6) give (3).

One can also first remove points with credit at least their remaining incident mass, as in [joint payments](joint.md). The remaining imbalance in (3) can only increase. Use (4) on the surviving triggers and surviving nontriggers. Thus it suffices to test trigger arguments with $(1-d-q-\xi)_+<p+X$. An alternative, without any removal step, is to use the full ranges for $p,q$ throughout (4) and (5).

## Converting these estimates to full payments

For the target $i$ put
$$
 \delta_i=x_i-d_i,\quad F_i=W(B_i)-G\delta_i,\quad
 D_i=\sum_{j\ne i} M_{ij},\quad K_i(\xi)=\sum_{j\ne i}K_{ij}(\xi).
$$
If for some $b>0$, with $\xi_0=\delta_i+\rho+b/2\ge0$, one has
$$
          K_i(\xi)\le b(\xi-\xi_0)
        \qquad (\xi_0\le\xi\le\xi_0+F_i/b),                   \tag{7}
$$
then $D_i\le F_i$. Upper bounds for $F_i$ and $\delta_i$ may replace the true values in this test, increasing the right endpoint of the interval when needed. For a larger $\xi_0$ we only require the test starting at the larger value.

Indeed let $t_z\in[0,1]$ be independent arrival probabilities from outside $B_i$ of total mass $l\le b$. As in [joint payments](joint.md), the missing-pair bound on the enlarged row gives
$$
  F_i\ge\int t_z(n(z)-\delta_i-\rho)-l^2/2
      \ge\int t_z(n(z)-\xi_0),
$$
strictly for nonzero total mass, since missing pairs among arrivals have expected mass at most $l^2/2-\rho\int t_z^2/2$. To maximize the last expression choose points of largest positive $n(z)-\xi_0$ up to mass $b$, using partial weight at the last value if necessary. The maximum equals
$$
             \min_{\xi\ge\xi_0}
                \left\{b(\xi-\xi_0)+\int (n(z)-\xi)_+\right\}.
$$
For instance the cutoff is $\xi_0$ if all positive entries fit, otherwise take the last value of $n$ used. The minimum is attained with $\xi\le \xi_0+F_i/b$. Now (3) summed over sources and (7) show that this expression is at least $D_i$, as required.

In particular we recover the simpler sufficient condition $D_i\le F_i$ whenever
$$
 \begin{aligned}
 \beta&\ge\max_{j\ne i}(X_j^*+(P_{ij}-S)_+),\\
 \min(D_i,F_i)&<\beta(1+d_i-S-2x_i-2\rho-\beta)/2,
 \end{aligned}                                                   \tag{8}
$$
using a common $S$ among the sources. Here $X_j^*$ bounds $x_j$ and $P_{ij}$ bounds $p$ at its triggers for $i$. To prove this, suppose $D_i>F_i$, set $b=2F_i/\beta$ for $F_i>0$, and test (7) at its upper endpoint. There $\xi=\delta_i+\rho+F_i/\beta+\beta/2$ and (2) holds, as it does throughout the interval. If $\xi_0<0$, (3) with zero on its right remains valid down to $\xi_0$ by monotonicity of the credits, so the same proof works. At $F_i=0$ one can use sufficiently small positive $b$ instead, or apply the one-point bound directly. As in [the ranked estimate](ranked.md), proving payment at every target yields a contradiction on summing.

These lemmas alone impose no new range of orders. Applying them still requires controlling the deficits and the pair counts.

