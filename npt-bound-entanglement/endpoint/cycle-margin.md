# Permutation cycles give a hierarchy of Werner inequalities independent of copy count

28 December 2026. **Research draft awaiting independent review.** Analytic deduction from an all-copy NPT Werner source. The coefficient identities are exact. The numerical interval used as an illustration depends on a separate preprint. This strengthens [grouped-margin.md](grouped-margin.md) at short distances. Neither result increases the assumed undistillability threshold.

## 1. Setup and conclusions

Use the notation of [grouped-margin.md](grouped-margin.md). Thus $1/d<T\le1/2$ is a Werner parameter known or assumed to be undistillable at all copy counts in dimension $d$, and
$$
 Z=T/(1-T),\quad \rho=(dT-1)/(d-T),\quad c=1/\rho-1,\quad
 S_z=I+z(I-F),\qquad z=t/(1-t),\quad t=-\alpha .
$$
The symbol $F$ denotes swap. For a vector of site parameters $0\le z_i\le Z$, write
$$
 W(\mathbf z)=\bigotimes_i S_{z_i},\qquad
 Q(\mathbf z)=\langle \operatorname{vec}C,W(\mathbf z)^\Gamma
        \operatorname{vec}C\rangle
$$
for any complex matrix $C$ of rank at most two. Partial transpose is on the second party. For uniform parameters denote this by $Q_z=q_t(C)/(1-t)^n$.

For any direction $0\le h_i\le 1-z_i/Z$, and any integer $k\ge1$,
$$
 \boxed{\left.\frac{d^k}{ds^k}
       \left[(1+s)^{k/\rho-1}Q(\mathbf z+s\mathbf h)\right]\right|_{s=0}
       \ \ge\ 0.}                                                     \tag{1}
$$
The corresponding derivative of the physical operator is itself preparable, up to positive scaling, from at most $n$ copies of the source, by local operations with shared randomness. In particular the first member bounds **all the descending coordinate derivatives simultaneously**:
$$
        \sum_i (1-z_i/Z)\,(-\partial_i Q(\mathbf z))_+
                                  \ \le\ c Q(\mathbf z).              \tag{2}
$$
Choose the upper weight on negative derivatives and zero elsewhere. For uniform $0\le y\le z<Z$ integration gives
$$
             Q_z\ge\left(\frac{Z-z}{Z-y}\right)^{cZ}Q_y,\qquad
             cZ=\frac{(d+1)T}{dT-1}.                                  \tag{3}
$$
In fact $Q_z/(Z-z)^{cZ}$ has nonnegative derivative, so no division by a possibly vanishing form is needed. A finite-step estimate often performs better. For any integer $m\ge1$ such that $m(z-y)\le1-z/Z$,
$$
                       \boxed{Q_z\ge\frac{m}{m+c} Q_y.}               \tag{4}
$$
The case $m=1$ is [grouped-margin.md](grouped-margin.md), equation (1). At every fixed $z<Z$, the ratio in (4) tends to one as $y$ approaches $z$ from below by taking the largest allowed integer. No constant in (2)–(4) grows with the number of sites.

## 2. Cancellation by permutation cycles

Partition the physical systems into $m$ blocks of local dimensions each at least $d$. A block may instead be empty with swap the scalar one. Let $F_j$ be the swap of block $j$, and put $D_j=I-F_j$. For a permutation $\pi$ on $m$ labels, let $\mathcal C(\pi)$ denote its cycles and $v(\pi)$ their count. Consider
$$
 \mathcal A=\sum_{\pi\in S_m}\theta^{v(\pi)}
          \prod_{B\in\mathcal C(\pi)}
                    \left(I-\rho\prod_{j\in B}F_j\right),
                   \qquad\theta=k/\rho.
$$
Every summand is preparable up to scaling. The middle factor for a cycle is the embedded and twirled Werner source mixed with separable noise, on the joint dimension of the blocks in that cycle. This is precisely the argument of [grouped-margin.md, §2](grouped-margin.md) using [Faisal, Lemma 1](https://arxiv.org/pdf/2611.34921v2#page=5). Each nonempty cycle needs at most one source copy, and a cycle containing only empty blocks contributes $1-\rho$. In all such sums normalize by the trace and adjust the classical probabilities by the traces of the branches.

Write $x^{\overline r}=\prod_{i=0}^{r-1}(x+i)$ and $x^{\underline r}=\prod_{i=0}^{r-1}(x-i)$, with empty products equal to one. The sum of $x^{v(\pi)}$ over permutations is $x^{\overline m}$, since the next label either starts a cycle or follows one of the current labels. The coefficient of $\prod_{j\in J} F_j$ in the formal expansion is
$$
                   (-k)^{\overline j}\,\theta^{\overline{m-j}},
                              \quad j=|J|.
$$
Indeed the selected set must be a union of whole cycles, whose weight per cycle changes from $\theta$ to $-\theta\rho=-k$. This vanishes for $j>k$. After substituting $F_i=I-D_i$, the coefficient of $\prod_{i\in J} D_i$ is
$$
 \begin{aligned}
 (-1)^j\!\sum_{\ell=j}^m{m-j\choose\ell-j}
               (-k)^{\overline\ell}\theta^{\overline{m-\ell}}
   &= k^{\underline j}(\theta-k+j)^{\overline{m-j}}.
 \end{aligned}
$$
This is the binomial convolution for rising factorials, obtained by multiplying the power series of $(1-t)^{-a}$ and $(1-t)^{-b}$. Multiply $\mathcal A$ by the positive scalar $(\theta-1)^{\underline k}/(\theta-k)^{\overline m}$. The resulting physical operator is
$$
        \boxed{\mathcal B_{m,k}=\sum_{J\subseteq[m],\,j=|J|\le k}
               k^{\underline j}(\theta-1)^{\underline{k-j}}
                               \prod_{i\in J} D_i .}                   \tag{5}
$$
The formula holds also for $m=0$. At $k=1$ we get the particularly simple operator
$$
                       (m+c)I-\sum_{i=1}^m F_i.                        \tag{6}
$$
All terms of degree two and above canceled exactly.

## 3. From the operators to the inequalities

At each physical site independently select $S_Z$ with probability $z_i/Z$, mark the site with probability $h_i$, and put the identity on it otherwise. On the set of marked sites use (5) with each marked site one block. The unselected factors in each monomial average to $S_{z_i}$, independently. For a fixed set $J$ of differentiated positions the weight is its coefficient in (5) times $\prod_{i\in J} h_i$. Thus the average operator equals
$$
             \left.\frac{d^k}{ds^k}
                [(1+s)^{k/\rho-1}W(\mathbf z+s\mathbf h)]
                    \right|_{s=0}
$$
by the product rule and multilinearity. The number of source copies needed is at most the number of sites. Local preparation followed by partial transpose preserves nonnegativity on the given test vectors. This proves (1).

For (4), select a singleton $S_Z$ with probability $z/Z$, one of $m$ colors with probability $z-y$ each, and an unmarked identity with the remaining probability. Put the sites with the same color in one block and use (6) on the colors. In the term containing $F_i$, the local average is $S_y$, since the sites of color $i$ contribute $F$ in place of $I$. In the first term all sites average to $S_z$. The resulting operator is exactly
$$
                      (m+c) S_z^{\otimes n}-m S_y^{\otimes n}.
$$
The color count can be larger than $n$. Empty blocks have already been included in the proof. As in the earlier note these particular inequalities for $n$ sites require only the $n$-copy source premise. The operators can be jointly prepared because they all use the same source.

## 4. Qutrit consequences

Taking the all-copy input $T=543/1579$ in [Faisal, arXiv:2611.34921v2, Theorem 2(c)](https://arxiv.org/pdf/2611.34921v2#page=3) gives $Z=543/1036,\ \rho=25/2097,\ c=2072/25,\ cZ=1086/25$. We use this external result as stated, without independently checking its certificate. At $t=167/500=0.334$, take $z=167/333,\ y=1/2$. The largest allowed $m$ in (4) is 28. Hence
$$
          q_{167/500}(C)\ge (333/500)^n\, (25/198)\,\|C\|_F^2
$$
by [sharp-ppt-margin.md](sharp-ppt-margin.md). At $t=1667/5000=0.3334$, one can take $m=304$ and the normalized coefficient is $475/1209$. These estimates hold for all $n$.

There is also a uniform localization statement. Let $p=\|C\|_F^2,\ \kappa=\|C\|_1^2-p,\ r=1/2$, and keep the product cone $\mathcal E$ from [uniform-stability.md](uniform-stability.md). If a nonzero $C$ at $r<z<Z$ meets or beats the proposed sharp value $Q_z(C)\le p-z\kappa$, then
$$
 \boxed{
 \frac{\operatorname{dist}(C,\mathcal E)^2}{p}\ \le\
      8240\left[\left(\frac{Z-r}{Z-z}\right)^{cZ}-1\right].}           \tag{7}
$$
Indeed $Q_r(C)\ge p-r\kappa+\operatorname{dist}(C,\mathcal E)^2/8240$, while (3) gives an upper bound in terms of $Q_z$. Use $0\le\kappa\le p$. When $m\ge1$ in (4) with $y=r$, the square bracket may also be replaced by $c/m$. Thus any sequence of putative sharp-curve counterexamples approaching $r$ has relative distance $O(\sqrt{z-r})$ from the minimizing products, even when its copy counts diverge. The constants here are large. This does not rule out such a sequence in that neighborhood.


## 5. Reproducibility

Run **python -B check_cycle_margin.py** with assertions enabled and standard Python. The script checks the examples, enumerates all permutations through six labels for 112 exact tests of (5), and independently enumerates 80 heterogeneous site assignments and derivative comparisons and 20 finite color comparisons. All arithmetic in these checks is rational. The log is check_cycle_margin.log. The companion notes provide the analytic inputs to (7).
