# Quantitative singular-value gap for four copies

This note uses Section 3 of [the singular-gap argument](singular-gap.md) and nonnegativity at three copies. The latter follows from [Tomar's theorem](https://hexagonmath.org/2611.00464v1), with a qutrit certificate replayed by [check_three.py](../check_three.py). All estimates concern unrestricted complex global minimizers at four qutrit copies.

Use $1/3\le t\le1/2$, and abbreviate ${\cal M}_t$ to $M$, $I-M$ to $A$. Assume
$$
  \beta=\max_{\mathrm{rank}(C)\le2,\,\|C\|_F=1}\langle C,AC\rangle
       =1+h,\qquad h\ge0.
$$
Let $X=AC$ at a maximizer, and let $s_1\ge s_2\ge s_3$ be its first three singular values.

**Claim.** For $g=1-s_3/s_2$ one has
$$
  g\ \ge\ \min\left\{10^{-10},
              \frac{(h+(1-2t)/3)^2}{120000}\right\}.           \tag{1}
$$
A first zero at $t=499/1000$, for example, would require $g\ge 1/270000000000$. This bound is aimed at controlling the degeneracy of the top-two truncation. It leaves the regime above this floor open.

## A small gap gives nearly constant partial traces

As in the qualitative proof choose singular vectors so that $D_j=u_jv_j^*$, $j=1,2,3$, and $C=(s_1D_1+s_2D_2)/\beta$. Put $q_j=\langle D_j,MD_j\rangle$, $b=\langle D_1,MD_2\rangle$. The eigenvector equations on the span of $D_1,D_2$ and Cauchy–Schwarz for $A$ give
$$
 (q_1+h)(q_2+h)=|b|^2\le(1-q_1)(1-q_2).
$$
Thus $q_1+q_2\le1$ and $1-q_2\ge q_1\ge(1-t)^4\ge1/16$.

For $\xi=(\cos\theta,e^{i\phi}\sin\theta)$, let $D_\xi$ use that linear combination of both pairs of singular vectors 2 and 3. Replace $D_2$ by $D_\xi$ in $C$ to obtain $C_\xi$. The maximality bound on $\langle C_\xi,AC_\xi\rangle$ and the explicit inner product $\langle C_\xi,X\rangle=(s_1^2+s_2^2\cos^2\theta+s_2s_3\sin^2\theta)/\beta$ give
$$
 \langle D_\xi-D_2,A(D_\xi-D_2)\rangle
          \le 2\beta g\sin^2\theta .                         \tag{2}
$$
On the part scalar at a specified site the eigenvalues of $A$ are at least $3/4$, since $1-3t\in[-1/2,0]$. As the scalar projection is $I_i\otimes\operatorname{Tr}_i/3$, we have $\|\operatorname{Tr}_i H\|_F^2\le4\langle H,AH\rangle$ for every $H$. Also $\beta\le3/2$. Set $\epsilon=\sqrt{12g}$, $T_i^{ab}=\operatorname{Tr}_i(u_a v_b^*)$, $a,b=2,3$. In (2) take $\theta=\pi/2$, or divide by $\sin^2\theta$, let $\theta\to0$ and average over the phase. For every site $i$ this yields
$$
 \|T_i^{22}-T_i^{33}\|_F\le\epsilon,\qquad
 \|T_i^{23}\|_F^2+\|T_i^{32}\|_F^2\le\epsilon^2.              \tag{3}
$$

In the rest of the proof take $g\le10^{-10}$, so $\epsilon\le1/25000$. The other case already satisfies (1). Write $F_i=T_i^{22}$. By the scalar-traceless decomposition,
$$
 A\preceq t\sum_i\operatorname{Tr}_i^*\operatorname{Tr}_i,
$$
since $1-(1-3t)^j\le3tj$ for every $j$. Thus some $i$ has $\|F_i\|_F^2\ge1/32$. Fix it and put $F=F_i$. The two-by-two block matrix $[T_i^{ab}]$ has rank at most three, by flattening each vector into a matrix with three columns. Its distance to $I_2\otimes F$ is at most $\sqrt2\epsilon$ in Frobenius norm by (3). The best rank-three approximation bound, applied to the repeated singular values of $F$, shows that
$$
 F_{\rm lead}=\sigma p q^*,\qquad
 \|F-F_{\rm lead}\|_F\le\sqrt2\epsilon,\qquad
 1/6\le\sigma\le1,                                          \tag{4}
$$
where $F_{\rm lead}$ here denotes a leading singular term of $F$ and $p,q$ have norm one. The upper bound follows from the partial trace of a unit dyad. To avoid an index ambiguity, $F_j$ below, when $j$ indexes a site, always means $T_j^{22}$.

## A three-dimensional estimate

Write $U_a,V_a$ for the flattenings at $i$ of $u_a,v_a$, with rows indexed by all other sites, so $T_i^{ab}=U_a V_b^*$. Form the three-by-two matrices $L=[U_a^*p]_a,\ N=[V_a^*q]_a$, where the brackets list the two columns. Both have operator norm at most one, by orthonormality of the unflattened vectors. From (3) and (4) the matrix $G=L^*N$ differs from $\sigma I_2$ in Frobenius norm by at most $\sqrt2\epsilon$. Let
$$
 d=(\sigma-\sqrt2\epsilon)^{-1},\qquad E=N G^{-1}L^*,\qquad J=I-E .
$$
Then $\|E\|_{\rm op}\le d$, $E$ is a rank-two idempotent, and $J$ has rank one and norm at most $1+d$. We claim for each $j\ne i$
$$
 \|F_j\|_F\le
 \left[\sqrt5\,d(2+d)+(1+d)(\sqrt2+d)\right]\epsilon.         \tag{5}
$$

For clarity let site operators on $F_j$ act at $i$ with identities elsewhere, and use a plain transpose $^{\mathsf T}$ on a local matrix. Then
$$
 \|N^{\mathsf T} F_j\|_F,\quad \|F_j\bar L\|_F\ \le\sqrt5\epsilon .
$$
For the first estimate the row corresponding to the column $V_3^*q$ of $N$ comes from contracting the ket $u_2$ with that column before tracing out $j$. The contracted ket is $U_2V_3^*q$, of norm at most $\epsilon$. A partial trace of a rank-one dyad has Frobenius norm at most the product of the vector norms. For the column $V_2^*q$, replace $F_j$ by $T_j^{33}$ at cost at most $\epsilon$, then use $U_3 V_2^*q$. The two bounds $\epsilon,2\epsilon$ give the claim. The right estimate follows by taking adjoints and interchanging the vector lists. Consequently
$$
  \|E^{\mathsf T}F_j\|_F,\quad\|F_j E^{\mathsf T}\|_F
      \le\sqrt5\,d\epsilon .
$$

The two columns of $(I-pp^*)U_2 N$ are zero and a vector of norm at most $\epsilon$, and $p^*U_2J=0$. It follows that
$$
 \|U_2J V_2^*\|_F
 \le \|(I-pp^*)F\|_F+
       \|(I-pp^*)U_2N G^{-1} L^* V_2^*\|_F
 \le(\sqrt2+d)\epsilon .
$$
For a rank-one $J=\ell e f^*$ with unit vectors $e,f$, contracting the distinguished central indices on both sides gives
$$
 \|J^{\mathsf T} F_j J^{\mathsf T}\|_F
 \le \ell^2\|U_2e\|\,\|V_2 f\|
 = \ell\|U_2J V_2^*\|_F .
$$
Indeed the remaining matrix is a partial trace over $j$ of the dyad with ket $U_2e$ and bra $(V_2 f)^*$, tensored with a unit local dyad and multiplied by $\ell^2$. Adding the three terms $E^{\mathsf T}F_j$, $J^{\mathsf T}F_j E^{\mathsf T}$, $J^{\mathsf T}F_jJ^{\mathsf T}$ proves (5).

## Comparison with three copies

Write $M'$ for the three-copy form operator away from $i$, $A'=I-M'$, and
$$
 B=\sqrt{(3t/2)\sum_{j\ne i}\|F_j\|_F^2}.
$$
The same scalar decomposition and $0\preceq A'\preceq(3/2)I$ give $\|(\mathrm{id}_i\otimes A')D_2\|_F\le B$. The one-site factor of $M$ has operator norm one in Frobenius space. Expanding the three spectator factors around the identity yields
$$
 \|MD_2-(D_2-tI_i\otimes F)\|_F\le B,\qquad
 q_2\ge1-t\sigma^2-B-2t\epsilon^2.                          \tag{6}
$$
Also $\|A'F_{\rm lead}\|_F\le\sqrt3 B+(3/2)\sqrt2\epsilon$, by tracing out $i$ and using (4).

Slice $u_1,v_1$ along $i$ into $y_l,z_l$. Define the three-by-three matrix $H(W)_{lm}=\langle y_l z_m^*,W\rangle$. Then $\|H(W)\|_F\le\|W\|_F$, and $H(F_{\rm lead})$ has rank at most one. Hence
$$
 \begin{aligned}
 |\langle D_1,I_i\otimes F\rangle|
 &\le\sqrt2\epsilon+\|H(F_{\rm lead})\|_F\\
 &\le\sqrt2\epsilon+\|H(M'F_{\rm lead})\|_F+\|A'F_{\rm lead}\|_F\\
 &\le\sigma\sqrt{q_1/(1-t)}+\sqrt3 B+(5/2)\sqrt2\epsilon .
 \end{aligned}                                               \tag{7}
$$
The first line bounds the error by $\|\operatorname{Tr}_i D_1\|_F\|F-F_{\rm lead}\|_F$ and the trace of a rank-one matrix by its Frobenius norm. For the last line use three-copy nonnegativity at $t$, which follows from the endpoint by the usual positive slicing expansion. On the span of each $y_l z_m^*$ and $F_{\rm lead}$, every element has rank at most two. Thus Cauchy–Schwarz for the restricted form bounds the squared entries of $H(M'F_{\rm lead})$ by $q'_t(y_l z_m^*)q'_t(F_{\rm lead})$. The last factor is at most $\sigma^2$, and the sum of the first factors is at most $q_1/(1-t)$ by $P_t\ge (1-t)I$ at the distinguished site.

Since $D_1\perp D_2$, (6) and (7) give an upper bound on $|b|$. For the lower bound use $|b|\ge h+\sqrt{q_1 q_2}$ and
$$
 \sqrt{q_2}\ge \sqrt{1-t\sigma^2}
                -\frac{B+2t\epsilon^2}{\sqrt{1-t\sigma^2}} .
$$
Combining, using $q_1\le1,\ \sqrt{1-t\sigma^2}\ge1/\sqrt2$, gives
$$
 h+\sqrt{q_1}\left(\sqrt{1-t\sigma^2}
                  -\frac{t\sigma}{\sqrt{1-t}}\right)
      \le4B+2\epsilon .                                     \tag{8}
$$
Indeed the coefficients on the right before rounding up are at most $1+\sqrt3/2+\sqrt2$ on $B$, and $5\sqrt2/4+\sqrt2\epsilon$ on $\epsilon$.

## Numerical constants using rational bounds

First, (4) gives $d\le7$. In (5) the bracket is less than 210, so $B\le315\epsilon$. If $\sigma\le4/5$, the left side of (8) is at least
$$
 \tfrac14\bigl(\sqrt{17/25}-(4/5)/\sqrt2\bigr)>0.064 ,
$$
while the right side is at most $1262/25000<0.051$. Thus $\sigma>4/5$, and $d\le13/10$. Now the bracket in (5) is less than 16, so $B\le24\epsilon$. Finally the left side of (8) is at least $h+(1-t)^{3/2}(1-2t)\ge h+(1-2t)/3$, by $\sigma\le1$. It follows that $h+(1-2t)/3\le98\epsilon$. Since $12\cdot98^2<120000$, (1) follows. $\square$

The estimate has intentionally loose constants. It cannot establish nonnegativity by itself. The factor $1-2t$ vanishes at the endpoint, where a strict gap without a lower bound on the violation $h$ is compatible with arbitrarily small positive gaps.


## Verification

Run [check_quantitative_gap.py](check_quantitative_gap.py) with Python and NumPy, with assertions enabled. It verifies the scalar roundings as rational inequalities and exercises the transposes and rank-one factorization of (5) on 60 deterministic complex cases at tolerance $10^{-9}$. These are regression checks. The proof of the general inequalities is given above.

