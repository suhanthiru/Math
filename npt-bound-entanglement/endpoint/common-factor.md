# Two rows sharing an opposite factor

28 December 2026. An explicit estimate at three qutrit copies and its consequence for stationary points at four copies. It is based on [mixed-wedge.md](mixed-wedge.md), [single-swap.md](single-swap.md) and [the three-copy trace bound](trace-bound.md). The constants are conservative.

Let $X,Y,B$ be arbitrary two-column matrices on three qutrits, and $A$ the vertical stack of $X,Y$. Write $x(z),y(z)$ for the two output rows after contracting all three physical sites against common covectors. Use the symmetric coefficient norm. Put
$$
      D(X,Y)=\|\det(x(z),y(z))\|_c^2,\qquad
      E(A,B)=q_3(XB^*)+q_3(YB^*).
$$
As usual $q_n(C)=\sum_J(-1/2)^{|J|}\|\operatorname{Tr}_J C\|_F^2$.

**Theorem.** Without any rank or normalization hypothesis on the three arrays,
$$
           D(X,Y)\|B\|_F^2\ \le\
                 1\,700\,000\,000\ \|A\|_{\rm op}^2 E(A,B).          \tag{1}
$$
For $r$ rows $A_1,\ldots,A_r$ use their full stack as $A$, the sum of $D$ over unordered pairs, and the sum of $q_3(A_j B^*)$ as $E$. Then (1) holds with the additional factor $r-1$ on the right by summation. In particular it applies to the full three rows of a four-qutrit frame. The sum of determinants in this case is its weight $w_i(A)$ at the row site $i$.

## 1. A three-copy estimate proved by an embedding into four copies

First take $A^*A=I/2$, $\|B\|_F=1$. On a new site $i$ use $\widehat A=(X,Y,0)$ and $\widehat B=(0,0,B)$ in row notation. Only off-diagonal blocks at $i$ occur in $\widehat A\widehat B^*$. Therefore
$$
 q_4(\widehat A\widehat B^*)=E(A,B),\qquad
 F_i(\widehat A,\widehat B)=D(X,Y).
$$
For the second identity the wedge of the two local columns of $\widehat A$ is supported on levels 1,2, and $\widehat B$ uses just level 3. With two instead of three original sites this embedding immediately proves the analogue of (1) with 5292, by (2) of the mixed-wedge note. With three original sites we first need an additional local compression.

Write $s_1\ge s_2$ for the singular values of $B$. By $q_3(Z)\ge(2/17)(\sigma_1(Z)-\sigma_2(Z))^2$ for rank at most two,
$$
            E(A,B)\ \ge\ \frac{2}{17}\left(\tfrac12-s_1s_2\right).
$$
Indeed the two squared Frobenius norms sum to $1/2$, and the product of the singular values of $XB^*$ is $s_1s_2\sqrt{\det X^*X}$, bounded by $s_1s_2\|X\|_F^2/2$. Use the same argument for $Y$. If $s_1^2>51/100$ the bound exceeds $10^{-5}$, sufficient since $D\le1$.

Otherwise $\det(B^*B)\ge 2499/10000$. Changing column coordinates multiplies the squared wedge by the squared modulus of the determinant. Therefore [the single-swap bound](single-swap.md) with three sites and $d=3$ implies there is a site $j$ among the three with
$$
                    w_j(B)\ge(5/24)s_1^2s_2^2\ge833/16000.
$$
In detail, for a normalized isometric frame the sum of weights is at least $5/32$, and the change to $B$ multiplies each by $4s_1^2s_2^2$.

In exterior coordinates $23,31,12$, collect the symmetric coefficients of the conditional wedge $h_j(B)$ as the rows of $H$. Let $P$ project onto a leading eigenvector of $H^*H$, and $R=I-P$ at site $j$. The top eigenvalue is at least $w_j(B)/3$. Hence with $d=\|PA\|_F^2$,
$$
 \frac{w_j(B)}3 d\ \le\ F_j(B,X)+F_j(B,Y)
        \ \le\ 5292s_1^2 E(A,B),\qquad d\le155520 E(A,B).
$$
For fixed $B$, $E(\cdot,B)^{1/2}$ is a seminorm by three-copy nonnegativity. Since $q_3\le\|\cdot\|_F^2$,
$$
 E(RA,B)\ \le\left(\sqrt{E(A,B)}+s_1\sqrt d\right)^2
                       \ \le\ 283^2 E(A,B).
$$
Now $R\widehat A$ is restricted to a plane at $j$. Use (3) of [mixed-wedge.md](mixed-wedge.md) for this site, retaining the term at the new site $i$. This gives
$$
 D(RX,RY)\le21168\|RA\|_{\rm op}^2 E(RA,B)\le10584 E(RA,B).
$$
The weight $D$ is a two-copy orthogonal projection probability of $\widehat A$. Its projection commutes with applying $R$ on both replicas at $j$. The loss is at most $1-(1-d)^2\le2d$. Thus
$$
             D(X,Y)\le(10584\cdot283^2+2\cdot155520)E(A,B)
                         <850\,000\,000 E(A,B)                       \tag{2}
$$
when $E>0$, and the weak bound also holds at zero. This argument only invokes the four-copy estimate on a restricted input.

By homogeneity, the weak version of (2) acquires a factor $\|B\|_F^2$ on the left for arbitrary $B$. For rank-two $A$, write $A=UM$, $U^*U=I/2$. Use that inequality on $U,BM^*$. The energy is unchanged, the squared determinant changes by $|\det M|^2$ from $U$ to $A$, and $\|BM^*\|_F^2\ge\sigma_{\min}(M)^2\|B\|_F^2$. This gives (1) since $\sigma_{\max}(M)^2=2\|A\|_{\rm op}^2$. For smaller rank $D=0$ and the result follows from the three-copy sign.

## 2. A lower bound independent of the negative stationary value

Suppose a four-copy rank-two $C=AB^*$ is stationary for $q_4(C)/\|C\|_F^2$ at $-h\le0$, with $A^*A=I/2,\ \|B\|_F=1$. At any site $i$, for any local line projection $P$ on the $B$ side put $e=\|(I-P)B\|_F^2$. Then
$$
                   e\ \ge\ \frac{w_i(A)}{1\,700\,000\,000+w_i(A)}.    \tag{3}
$$
Hence a site with nonvanishing determinant weight on one plane cannot have its opposite factor arbitrarily close to a single local line, even if $h$ is allowed to shrink.

To see this, write $C_0=CP,\ C_1=C(I-P)$. Stationarity gives $(q_4+h\|\cdot\|_F^2)(C_0)=(q_4+h\|\cdot\|_F^2)(C_1)$ by testing the associated Hermitian form on $C_0-C_1$ against $C$ and taking real parts. If $e\le1/2$, this implies $q_4(C_0)\le q_4(C_1)\le e/2$. Use the local basis in which $PB$ has sole nonzero row $B_0$, of squared norm $1-e$. In $q_4(C_0)$ the corresponding diagonal row cost has coefficient $1/2$ and the other two costs have coefficient 1. By (1) summed over pairs,
$$
 w_i(A)(1-e)\le1\,700\,000\,000\sum_k q_3(A_k B_0^*)
                     \le 3\,400\,000\,000 q_4(C_0)
                     \le 1\,700\,000\,000 e .
$$
For $e>1/2$ the claim is immediate.

At any negative stationary point there must be at least two distinct sites with $w_i(A)>1/54000$ by [dominant-site.md](dominant-site.md), and one with $w_i(A)\ge25/1152$. In particular at each of those two sites every such line omits more than $1/(91\,800\,000\,000\,001)$ of the normalized $B$ mass. The corresponding trace-one marginal of the co-range plane has mass at least $e/2$ outside that line because $BB^*\preceq P_{\operatorname{ran}B}$. Apply the same argument to $C^*$ with its own isometric gauge. The sites need not agree on the two sides. None of this yet precludes full three-level local support.

## 3. Checks

The proof uses (2) and (3) of mixed-wedge.md, the bound of trace-bound.md and the analytic single-swap and dominant-site notes. In this repository keep the directory structure and use Python with assertions enabled, NumPy and python-flint. Run the three commands in Section 5 of mixed-wedge.md from endpoint, then

    python -B integer_tn.py tn3.npz
    python -B check_common.py

The constants are checked as fractions and the direct contractions and projections are exercised in 42 cases in check_common.log. They include deficient and nearly vanishing cases.
