# A lower bound of 0.36 for the sum of the two largest deficits

**Research draft, 16 December 2026.** This strengthens the [contact estimate](contacts.md). The calculation uses only elementary missing-pair inequalities in the [pivot reduction](peeling.md), the matching bound recalled below, and the integer checks in [ranked.py](ranked.py). The arithmetic program does not check the graph deductions.

## Setup and result

Measure vertices in units of $\rho=1/r$ and pairs in units of $\rho^2$. Write $G=1-\rho$. Integrals over points use measure $\rho$ per point. Suppose there are $kr+1$ points with independence number at most $k$ in the specified color, where $k\ge 2$. There are $k$ independent pivots and each point meets either one or two of them in its closed neighborhood. At most $r$ points are doubles, those meeting two pivots. Suppose no clique has size $r$, and the mass $W(U)$ of missing pairs in any set of mass $\mu(U)$ satisfies
$$
                          W(U)\ge G(\mu(U)-1).
$$
As in the pivot reduction the points meeting only pivot $i$ form a clique $C_i$, including that pivot. Write $d_i=1-\mu(C_i)$ in decreasing order. Thus $\sum_i d_i+\rho\le1$, and all $d_i\ge\rho$.

**Claim.** If $r\ge500$, then $d_1+d_2>0.36$.

Suppose instead $d_1+d_2\le0.36$. Use $R=1/500$. Give the largest deficit type 0 and all others type 1. The first case with $d_1\le0.18$ uses only type 1. For each type $a$ the certificate uses an interval $I_a=[l_a,h_a]$ containing its deficits. For distinct indices of types $a,b$ use positive constants $V_a,V_b,S_a,S_b$ satisfying
$$
 (V_a-R)(V_b-R)\ge h_a h_b,\quad V_a,V_b>R,\qquad
 S_a S_b\ge R+h_a h_b .
$$

## One pair of indices

Write $b=d_j,d=d_i$ for a source $j$ and a different target $i$. To reduce notation use $V_j,V_i,S_j,S_i$ for the constants at their respective types. Write $g$ for edge mass across $C_j,C_i$. From the bound on $W(C_j\cup C_i)$,
$$
                  0\le g\le D=bd+\rho(1-b-d).
$$
For any double on $j,i$ with miss masses $p,q$ in these cliques, the missed lists are completely joined across. Otherwise the double, two nonadjacent points in the lists, and the other pivots would be independent. The union of these lists is a clique. Consequently
$$
 pq\le g,\qquad p+q\le G,\qquad q\le G-d .
$$
The last bound uses adjacency to pivot $i$. By [the two-clique calculation](pair.md), $(p-\rho)(q-\rho)\le bd$. In detail, applying the bound on $W$ to the two cliques and this double gives $g\le D+\rho(p+q-G)$, so $(p-\rho)(q-\rho)\le bd-\rho(b+d)+2\rho^2\le bd$.

Assign each double to a support minimizing the ratio of its miss mass to that support's $V$, with arbitrary ties. It misses at most $V$ there by the product condition. In particular for a double assigned to $j$ with partner $i$, put $s=V_j/V_i$. Then $p\le s q$ and
$$
              p\le m=\min\{V_j,\sqrt{sg},\rho\max(1,s)+\sqrt{sbd}\}.        \tag{1}
$$
Indeed if $p>\rho\max(1,s)$ then $p-\rho$ and $s(q-\rho)$ are both at least $p-\rho\max(1,s)>0$.

Let $X_j$ be all doubles assigned to $j$, with mass $x_j$. We call the ones with partner $i$ the triggers from $j$ to $i$. For **any** subfamily of these triggers with mass $u$, put $P=\int p$ over it. With $c=G-d$ and any constant upper bound $m$ from (1) or larger, provided $m<c$, we have
$$
       P\le m u,\qquad
       (c-m)P\le m(D-g)+u\big[g-m(d-u/4)\big].                      \tag{2}
$$
To prove this, let $\ell=G-p-q\ge0$. No three triggers in this subfamily can be independent, since we may keep all other pivots. They have missing mass at most $u^2/4$ by Mantel. Applying the lower bound on $W$ to both cliques with this subfamily gives
$$
                      \int\ell\le D-g+u^2/4.
$$
From $(m-p)(c-q)\ge0$ we obtain $(c-m)p\le pq-m(d-\ell)\le g-m(d-\ell)$. Integrate to obtain (2). This is the estimate used in both directions below.

## Bounding the assigned masses

Fix a source $j$ and a current upper bound $X$ on $x_j$, initially 1. Write $a$ for its type. Choose a nonnegative slope $\nu$. For each target type $i$ use a constant $\lambda_i\ge0$ giving $P\le\nu u+\lambda_i d$ for all $u\le X$ in (2). Take zero if $m\le\nu$. Otherwise it suffices to dominate
$$
             \frac{m(D-g)}{(c-m)d}
         +\frac{X[g-m(d-X/4)-\nu(c-m)]_+}{(c-m)d}.               \tag{3}
$$
Here $[t]_+=\max(t,0)$. Sum over all partner indices. For the source and **any** subset of its assigned points of mass $y$, the mass of their misses in $C_j$ is at most
$$
             \min\{V_j y,\nu y+C\},\qquad
             C=\lambda_1(1-l_a)+(\lambda_0-\lambda_1)_+h_0 .
$$
This uses $\sum_{i\ne j}d_i\le1-l_a$, with at most one index of type 0. If $j$ itself has type 0, put $\lambda_0=0$.

For either pair $(v,F)=(V_j,0)$ or $(\nu,C)$, applying the missing-pair inequality to this subset with $C_j$ shows
$$
              y(1-v-y/2-\rho/2)\le b+F .
$$
Let $A=1-R-v$. If $A>0$ and $A^2\ge2(h_a+F)$ we may replace $X$ by the smaller of $X$ and any $x_0\le A$ with $x_0(A-x_0/2)\ge h_a+F$. Indeed if $x_j>x_0$, choose $x_0<y\le x_0+\rho$ among the possible masses. The last inequality then fails. The certificate rounds the smaller root upwards and repeats this step up to five times, retaining a valid pair $(v,F)$ for the last improvement.

Write $X_a^*$ for the resulting upper bound on assigned mass in type $a$. With $A=1-R-V_j$ and $b\le B$ we may also use
$$
             x_j/b\le 2/(A+\sqrt{A^2-2B})                       \tag{4}
$$
if $A^2\ge2B$, by the same first-crossing argument applied with the true deficit.

## Incoming pairs

Set $B_i=C_i\cup X_i$ and $B_i^*=W(B_i)-G(x_i-d_i)\ge0$. Give each missing pair within any $B_j$ a target as in [the contact estimate](contacts.md). A pair of kind P consists of one private point and one assigned double, and its target is that double's other support. A pair of kind D consists of two assigned doubles. Its target is the other support of at least one of the two. If $n_i(y)$ denotes mass of neighbors in $C_i$, we may make the choices such that
$$
       n_i(y)+n_i(z)\ge
       \begin{cases}
             1-d_i&\text{for P},\\
             1-d_i-S_i&\text{for D}.
       \end{cases}                                                \tag{5}
$$
Indeed, with just one possible target every point in its clique sees at least one endpoint. With two, all pairs across the two lists avoiding both endpoints must be edges by extension with the other pivots. The cut and product bounds give the stated choice.

Write $D_i^*$ for the total mass received. Fix a target $i$ with $d=d_i\in[l,h]$, $x=x_i$ and $Z=1+l-S_i-2R$. Each source $j$ contributes P mass equal to $P$ in (2) for the entire group of triggers from $j$ to $i$.

Consider a matching of mass $t$ of the D pairs from $j$ with this target, meaning a matching of $tr$ pairs. Each such pair includes a trigger. For each endpoint $y$ let $p_y$ be its miss mass in $C_j$. In adjoining all $2tr$ endpoints to $C_i\cup C_j$, each endpoint contributes at most $1-d-n_i(y)+p_y$ misses in mass against these cliques. Between endpoints we allow missing mass up to $2t^2$. The lower bound on $W$ therefore gives
$$
       D-g+2t^2\ge\int (n_i(y)+d-\rho-p_y)\ge t(Z-V_j-m).          \tag{6}
$$
Here the integral uses the $2tr$ endpoints and the last step uses (5) and (1).

If $H=Z-V_j-m>0$ and $H^2-8(D-g)>4R^2$, then
$$
               t\le\frac{2(D-g)}{H+\sqrt{H^2-8(D-g)}} .
$$
The open interval between the roots of (6) has length greater than $R\ge\rho$, and all smaller matchings must also satisfy (6). Always $t\le x_j/2$. Thus with $t$ now the maximum matching mass the incoming D mass from $j$ is at most
$$
        \min\{x_j^2/2,\ \max(t(x_j-t/2),2t^2+\rho t)\}.           \tag{7}
$$
This is the [matching estimate in the finite proof](finite-proof.md), obtained by deleting $a$ vertices in Tutte–Berge and bounding the remaining edges by $\binom{2(tr-a)+1}{2}$. The total bound including edges at the $a$ vertices is convex in $a$ on $[0,tr]$. Its two endpoint values, after scaling and dropping a negative linear term, give (7).

For each source type $a$, bound the sum of (2) and (7) divided by $b=d_j$ from above by $\lambda_a$. Hence
$$
              D_i^*\le L=\lambda_1(1-l)+(\lambda_0-\lambda_1)_+h_0.       \tag{8}
$$
Set $\lambda_0=0$ for a type 0 target.

## Applying the contact argument

Choose $\beta_0>0$ so that $X_a^*/\beta_0+V_a/(\beta_0+S_i)\le1$ for every possible source type $a$. Put
$$
 \beta=\max(\beta_0,Z/2-x),\quad T(x)=\tfrac12\beta(Z-2x-\beta).
$$
The first estimate in [the contact proof](contacts.md) gives
$$
         \min(B_i^*,D_i^*)<T(x),\quad T(x)>0
            \quad\Longrightarrow\quad D_i^*\le B_i^*.                \tag{9}
$$
Its proof uses just the masses $X_a^*,V_a$, (5) and the lower bound on $W$. It permits our new assignment rule. In brief, for a hypothetical mass $B_i^*<D'<\min(D_i^*,T(x))$, scale all incoming pair weights to total $D'$. Independently adjoin endpoints to $B_i$ with probabilities given by their scaled incident P and D degrees divided by $\beta+S_i$ and $\beta$ respectively, added together. The bound on $\beta_0$ ensures these are probabilities. If the expected total mass is $s$, then $s\le2D'/\beta<Z-2x-\beta$. The missing-pair bound in expectation and (5) give
$$
                     B_i^*\ge D'+\tfrac12 s(Z-2x-\beta-s)>D',
$$
a contradiction.

For the target's own outgoing bound $(v,F)$ we have
$$
          B_i^*\le h-x(1-x/2-R/2)+\min(V_i x, vx+F).
$$
The check establishes the premises of (9) using this inequality and (8). Summing (9) is impossible because $\sum_i D_i^*=\sum_i W(B_i)$ and $\sum_i B_i^*=\sum_i W(B_i)-G\rho$. This proves the claim subject to the arithmetic below.

## Checking the inequalities

Run `python -B ranked.py`. The unit for fixed point quantities is $10^{-9}$. All divisions meant as upper bounds use ceilings. Lower square roots use integer square root, upper square roots use its ceiling. The program uses the following choices.

1. For $m=180,182,\ldots,360$ use $I_0=[(m-2)/1000,m/1000]$ and $I_1=[0,0.36-l_0]$, except for the first case where both intervals are $[0,0.18]$ and all rows have type 1. In this case the values computed for the two source types agree. The four integers from `pick` specify $a,k,n_0,n_1$. Use $V_0=R+1000h_0/a,\ V_1=R+h_1 a/1000$, both rounded up, $S_1=\sqrt{h_1^2+R}+k/1000$ rounded up, $S_0=(h_0h_1+R)/S_1$ rounded up. Use $\nu=n_j/1000$ by source type.
2. In both (3) and (8) split the unit range of $\theta=g/D$ into subintervals $[\theta_-,\theta_+]$ together with the variable deficit. For $b\le B,\ d\le d_+$ use $\rho_*=\min(R,B,d_+)$ and upper bounds
$$
 D_*=B d_++\rho_*(1-B-d_+),\qquad
 g\le\theta_+D_*,\qquad D-g\le(1-\theta_-)D_* .
$$
These bounds on $D$ follow by first increasing $b,d$ at fixed $\rho$, then increasing $\rho$. For its ratio to $d\ge d_-$, use $D/d\le1-d_-$ if $d_-\le R$, and otherwise $D/d\le B+(R/d_-)(1-B-d_-)$. Use the same formula with $b,d$ exchanged for $D/b$. Use (1) at the upper bounds and replace $c$ by $1-d_+-\rho_*$. In (2) the chosen $m$ can be held fixed throughout a box. These replacements give upper bounds on both positive terms in (3). If $d_-=0$ and the second term is needed, split the interval further. At very small $d_+$, $m\le\nu$.
3. For (8) with $b\in[b_-,B]$ use an upper bound $p_*$ on $x_j/b$ from (4) and $X_a^*/b_-$ where applicable. Put $x_*=\min(X_a^*,p_*B)$. The bound on P mass divided by $b$ is
$$
         \min\left(mp_*,\ \frac{m(D-g)/b+p_*[g-m(l-x_*/4)]_+}{c-m}\right).
$$
For (6) use a lower bound on $H$, an upper bound on $D-g$ and $x_*/2$, giving an upper bound $t_*$ on $t$. For D mass divided by $b$ use the minimum of $p_* x_*/2,\ p_*(t_*+R/2)$, and, if $b_->0$, (7) with $x_*,t_*,R$ divided by $b_-$. The second bound uses $2t\le x_j$ in (7). The expression $t(x_*-t/2)$ is increasing up to $x_*$.
4. The routines for (3) and (8) start with a bound of zero and cover both variables by recursive bisection. A box whose upper bound does not increase the current maximum can be skipped. At the last depth update the maximum using the entire box upper bound. The choice of depth 11 or 14, and of the order of subdivision, affects only precision. Either successful test suffices.
5. For each target interval, refine the bound on $x$ from the type by the same first-crossing formula using $h$ in place of $h_a$. Call the result $X$. At $X$ check $T(X)>0$, guaranteeing positivity to the left. For either affine outgoing bound, $T(x)$ minus the corresponding quadratic upper bound on $B_i^*$ is concave, as in [the contact proof](contacts.md). The program either uses the same outgoing bound at both ends of $[0,X]$, or finds a splitting point $y$ and checks the same outgoing bound at $y,X$. On $[0,y]$ check $T(y)>L$, sufficient by monotonicity. The search procedure for $y$ only suggests a point. These endpoint tests justify its use. A type 1 target interval may be bisected up to eight times.

The run passed 72 cases at depth 11 and 19 at depth 14. Including preliminary and refined boxes, it visited 1,405,670 outgoing, 1,736,978 incoming and 1,011 target boxes. The checked slack $T(y)-L$ on successful split tests was at least $22861/10^9$.

