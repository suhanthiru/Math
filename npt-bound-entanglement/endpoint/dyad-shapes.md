# A four-copy test using the two rank-one terms separately

Let $H=(\mathbb C^3)^{\otimes4}$, and use
$$
 b(X,Y)=\sum_{J\subseteq[4]}(-1/2)^{|J|}
       \operatorname{Tr}[(\operatorname{Tr}_J X)^*\operatorname{Tr}_J Y],
 \qquad q(X)=b(X,X).
$$
Write $P_x=xx^*$, including for unnormalized vectors. We use the [Mishra–Senthilkumar Hermitian four-copy theorem, Theorem 3](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/four-replica-notes/FOUR_COPY_THEOREMS.md). Its sole input to the argument is the inequality
$$
 |b(P_x,P_y)|\le\sqrt{q(P_x)q(P_y)}                              \tag{1}
$$
for all $x,y$. Indeed this real pairing satisfies (1) by testing $q(rP_x+sP_y)$ for all real coefficients. We also use $q(uv^*)\ge\|u\|^2\|v\|^2/16$ from the crossed formula with $(I-F/2)^{\otimes4}$, where $F$ is the swap.

## Statement

For a nonzero dyad $D=uv^*$ with $u,v$ independent, take any two-column basis $U$ of their span. Write $[u,v]=U L$ and put $\Delta=|\det L|^2$. Take **any** positive definite two-by-two Hermitian $R$ of determinant one. Define
$$
 \begin{split}
 q_D &=q(D),\qquad k_D=|b(D,D^*)|,\qquad
 m_D=\tfrac14\Delta\,q(U R U^*),\\
 g_D^+ &=(q_D+k_D)/2+m_D,\qquad
 g_D^-=(q_D-k_D)/2+m_D.
 \end{split}                                                       \tag{2}
$$
One may take the infimum of $m_D$ over $R$, which is independent of the basis $U$ by congruence and rescaling. When $u,v$ are dependent take $m_D=0$, giving $g_D^+=q_D,\ g_D^-=0$.

**Theorem.** For any two nonzero complex dyads $D,E$,
$$
 |b(D,E)|\le \sqrt{g_D^+g_E^+}+\sqrt{g_D^-g_E^-}.                  \tag{3}
$$
In particular, the condition
$$
          \sqrt{g_D^+g_E^+}+\sqrt{g_D^-g_E^-}\le\sqrt{q_D q_E}     \tag{4}
$$
implies $q(zD+wE)\ge0$ for **every** complex $z,w$, strictly positive for $(z,w)\ne(0,0)$ if (4) is strict. The test uses only the within-plane data of each term. Each plane can be rotated independently by arbitrary sitewise unitaries without changing the conclusion. Any negative rank-two matrix must violate (4) for every dyadic splitting and every choice of the two positive matrices.

There is also a conclusion with one term arbitrary within the set of Hermitian projectors of rank one, up to scale. If $D=uv^*$ satisfies
$$
 q(D)-|b(D,D^*)|\ \ge\ \sqrt{q(P_u) q(P_v)}+b(P_u,P_v),           \tag{5}
$$
then $q(zD+wP_e)\ge0$ for **every** vector $e$ and all $z,w$. For independent $u,v$, take $U=[u,v]$ and $R=\operatorname{diag}(s,1/s)$. Minimizing over $s>0$ gives $2m_D=\sqrt{q(P_u)q(P_v)}+b(P_u,P_v)$. Thus (5) is enough for $g_D^+\le q_D$. Dependent $u,v$ give the conclusion directly from (1).

## Proof

For a dyad $D$ put $H_1=(D+D^*)/2,\ H_2=(D-D^*)/(2i)$. On real $x=(x_1,x_2)$ set $H(x)=x_1H_1+x_2H_2$, and let $Q_D$ be the real symmetric matrix with $x^TQ_D x=q(H(x))$. This matrix is positive semidefinite by the Hermitian theorem. It has trace $q_D$, as $b$ is real on Hermitian entries. The difference of its eigenvalues is $k_D$ by expanding $b(D,D^*)$. Consequently $G_D=Q_D+m_D I_2$ has eigenvalues $g_D^+,g_D^-$.

We first prove that $H(x)$ is a signed sum of two positive dyads $P_{r_j}$ with
$$
 H(x)=\sum_j t_j P_{r_j},\qquad
 \left(\sum_j |t_j|\sqrt{q(P_{r_j})}\right)^2\le x^T G_D x .        \tag{6}
$$
It is immediate for dependent vectors or $x=0$. Otherwise write $H(x)=U h U^*$. In the basis $[u,v]$ the coefficient matrix has zero diagonal and off-diagonal entries $(x_1\mp i x_2)/2$. Thus
$$
             \det h=-\Delta\,\|x\|^2/4 .
$$
Diagonalize $R^{-1/2} h R^{-1/2}$ in an orthonormal pair $f_1,f_2$, with eigenvalues $\lambda,-\mu$ for $\lambda,\mu>0$. Then $\lambda\mu=\Delta\|x\|^2/4$. Take $r_j=U R^{1/2}f_j$ and write $P=P_{r_1}, S=P_{r_2}$. Now $H(x)=\lambda P-\mu S$ and $P+S=URU^*$. We obtain
$$
\begin{split}
 (\lambda\sqrt{q(P)}+\mu\sqrt{q(S)})^2-q(H(x))
    &=2\lambda\mu(\sqrt{q(P)q(S)}+b(P,S))\\
    &\le \lambda\mu\,q(P+S)=m_D\|x\|^2 .
\end{split}
$$
This proves (6).

Do the same for $E=K_1+iK_2$. For the real matrix $B_{ij}=b(H_i,K_j)$, (1) and (6) give
$$
       |x^T B y|\le\sqrt{x^T G_D x}\sqrt{y^T G_E y}.
$$
Equivalently $B=G_D^{1/2} T G_E^{1/2}$ with a real contraction $T$, using inverses on the supports. Since $b(D,E)=B_{11}+B_{22}+i(B_{12}-B_{21})$, its modulus is the maximum of $\operatorname{Tr}(O B)$ over real rotations $O$. For each rotation,
$$
 \operatorname{Tr}(O B)\le\|G_E^{1/2} O G_D^{1/2}\|_* .
$$
The squared nuclear norm on the right is
$\operatorname{Tr}(G_E O G_D O^T)+2\sqrt{\det G_D\det G_E}$.
The first term is bounded by $g_D^+g_E^++g_D^-g_E^-$ by diagonalizing the two real symmetric matrices. This proves (3) and hence (4). For a fixed relative phase one can keep the particular rotation in this last trace instead of maximizing.

The argument works at any copy count where (1) is known. It does not prove (1) for arbitrary copy count.

## Optimizing the two-by-two matrix

For a numerical evaluation in (2), form the real symmetric four-by-four matrix $A$ of the quadratic form
$$
 x\longmapsto q\left(U(x_0 I+x_1\sigma_x+x_2\sigma_y+x_3\sigma_z)U^*\right).
$$
Here the $\sigma_j$ are the Pauli matrices. The Hermitian input gives $A\succeq0$. Set $J=\operatorname{diag}(1,-1,-1,-1)$. Then
$$
 \inf_R q(URU^*)=\max\{0,\lambda_{\max}(A^{1/2} J A^{1/2})\}.       \tag{7}
$$
Indeed the constraint on $x$ is $x^T J x=1,\ x_0>0$, where the latter sign can be dropped by evenness. For $A\succ0$ the least quotient is the reciprocal of the unique positive eigenvalue of $A^{-1/2} J A^{-1/2}$. Its inverse is $A^{1/2} J A^{1/2}$. Replacing $A$ by $A+\epsilon I$ and taking the decreasing limit proves the singular case, since the two infima over $x$ and $\epsilon>0$ commute. Congruence by a basis change rescales the determinant constraint by the squared modulus of its determinant, which cancels the change in $\Delta$.

The script dyad_test.py evaluates (7) in floating point. It tested (3) on 144 seeded complex pairs and gave a normalized right side of about $0.9881$ for the example below. The integer test uses explicit choices of $R$ and needs no eigenvalue computation.

## Exact transverse example

Use computational basis words without normalization. Take
$$
\begin{array}{ll}
 e=0012+1120+2201+0000+1212,& f=0001+1122+2210,\\
 u=3(0000)+1111+2222,&v=3(1212)+2020+0101 .
\end{array}
$$
Use $D=e(7e+f)^*$ and $E=uv^*$. The respective bases in (2) are $[e,f]$, $[u,v]$, with $R=I$ in each. Both determinants have modulus one. For this calculation multiply **all** pairings and the resulting $g$'s by 16. The exact data are

| Dyad | $q_D$ | $k_D$ | $4m_D$ | $4g_D^+$ | $4g_D^-$ |
|---|---:|---:|---:|---:|---:|
| First | 10753 | 10633 | 328 | 43100 | 568 |
| Second | 1480 | 0 | 1700 | 4660 | 4660 |

The scaled cross term is 1008. The strict inequality (4) follows from
$$
 z=4(10753)(1480)-1165(43100+568)=12784540>0,\qquad
 z^2-4(1165)^2(43100)(568)=30540647891600>0 .
$$
The four vectors $e,7e+f,u,v$ are linearly independent. At each of the four sites, for each of the pairs $(e,u)$ and $(7e+f,v)$, the six fibers on the other sites are independent. Thus for $zw\ne0$ the range and co-range of $zD+wE$ have zero intersection and **every** nonzero vector in either has Schmidt rank three across every one-site cut. No vector in either plane factors across one site. The strict inequalities and ranks persist under sufficiently small perturbations, with the bases in (2) varied continuously.

For the second dyad (5) alone holds strictly. Its left side minus $b(P_u,P_v)$ in the same scale is $1359$, against $729$ on the square-root term. Condition (5) can fail. With $u=0000+1111+2222$ and $v=0120+1201+2012$, those two numbers are $63$ and $105$. Failure has no sign implication for $q$.

## Reproduction and attribution

Run check_shared.py with Python, NumPy and python-flint. The partial traces, comparisons and all ranks of these examples are checked with integers.

    python -B check_shared.py

The published Hermitian input has its own [matrix-valued verifier](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/four-replica-notes/code/exact4L/verifyL.py). The wrapper replay_shared.py checks the pinned Git blob identifiers in references/shared_refs.json and runs that unmodified verification code with a restricted data reader. With gmpy2 and NumPy installed, the following command fetches missing original files from the pinned revision into the local references folder and checks them. Omit the flag for an offline replay with those files available.

    python -B replay_shared.py --download

The replay in replay_shared.log gave zero residuals on all three identities in 1331 coordinates, positive semidefinite results on all 286 lifted blocks, and 77 successful cases from 11 point files. The replay checks the supplied rational identities and matrices, with sample evaluations of the map. The proof of the original relaxation remains the authors' work. The criterion here is sufficient and leaves unrestricted four-copy positivity open.
