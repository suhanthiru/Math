# Interpolation with three unrestricted qutrits

28 December 2026. Corollaries of the analytic [adaptive argument](adaptive-qubit.md) and previously certified finite-copy inequalities.

Use $p=\|C\|_F^2,\ l=\|C\|_1^2,\ \Delta=2p-l,\ u=1-2t$. All matrices have rank at most two, over the complex numbers. All sites are qutrits, with $0\le t=-\alpha\le1/2$. A site is restricted when one of the two singular planes is supported locally in two levels. Equivalently a local plane suffices for the range or the co-range, with the choice of side independent at each site. Smaller local dimensions follow by zero padding.

Let $T=399/1000$. If at most **four** sites are unrestricted, the sharp [trace-norm inequality](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1215-L1224)
$$
              q_n(t,C)\ge(1-t)^{n-1}(p-tl)
$$
holds through $T$. Start at four copies with [sharp399.md](sharp399.md), padding by rank-one unit projectors if needed. Then apply (8) of adaptive-qubit.md.

With at most **three** unrestricted sites, for $T\le t\le 1/2$ one has
$$
 \begin{split}
 \lambda(t)&=\frac{T(1-2t)(1-t)}{t(1-2T)(1-T)},\\
 q_n(t,C)&\ge(1-t)^{n-1}
 \left(1-\frac{t^2[1-\lambda(t)]}{34(1-t)^3}\right)(p-tl).
                                                               \tag{1}
 \end{split}
$$
In particular the fraction of the proposed sharp bound is at least $16/17$ on the whole interval, since the loss factor increases with t on the interpolation interval. The fraction equals one at $T$.

## Three-copy identity

Write $H=|\operatorname{Tr}C|^2$, $S_j=\sum_{|J|=j}\|\operatorname{Tr}_J C\|_F^2$. On three sites let
$$
 F=2p+l-S_1,\quad K=(l-H)/2,\quad E=8q_3(1/2,C)-\Delta .
$$
The [refined first-order inequality](first-order-three.md) gives $F\ge K\ge0$. The [singular-value bound](trace-bound.md) gives $E\ge-\Delta/17$. Matching the three coefficients of $t,t^2,t^3$ yields
$$
 q_3(t,C)-(1-t)^2(p-tl)=tu(F-tK)+\tfrac12t^2 E .                \tag{2}
$$
For $t\ge T$, $F-tK\ge(1-t)(F-TK)/(1-T)$ since $F-K\ge0$. Thus after division by $t^2$ the left side of (2) is at least $\lambda(t)$ times its similarly rescaled value at $T$, plus $[1-\lambda(t)]E/2$. The first term is nonnegative by the four-site input and padding. This proves the more precise three-site estimate
$$
            q_3(t,C)\ge(1-t)^2(p-tl)-\frac{t^2}{34}[1-\lambda(t)]\Delta.
$$
Since $p-tl\ge(1-t)\Delta$ by $p\ge\Delta$, this implies (1) at three sites. Its coefficient is nonnegative and therefore propagates to every additional restricted site by the adaptive argument. The bound at one or two sites follows from the sharp inequality already proved there.

## Four unrestricted sites near the endpoint

Let $\epsilon\ge0$ be any certified unrestricted four-copy number such that $q_4(1/2,C)\ge-\epsilon p$. The [graded bound](graded-four.md) gives
$$
 q_4(t,C)\ge \big[(1-t)^3 u-16t^4\epsilon\big]p
              + t\big[(1-t)^3-t^3\big]\Delta .
$$
For $t<1/2$ put
$$
          k(t)=(1-t)^3-\max\{16t^4\epsilon/u,\ t^3\}.
$$
If $k(t)\ge0$, use $p-tl=up+t\Delta$ to get
$$
            q_n(t,C)\ge (1-t)^{n-4} k(t)(p-tl)                  \tag{3}
$$
whenever $n\ge4$ and at most four sites are unrestricted. In particular each added site costs the factor $1-t$ in this estimate. This improves the power of $1-2t$ in a transfer based on squared norms alone. The [two-extra-cuts bound](two-extra-cuts.md) permits $\epsilon=113/4565000000$ and $t=0.4999999$, with $k(t)>1.5\cdot10^{-7}$.

All premises above are separate earlier proofs. The identity (2), the signs at the specified parameters and the factor $16/17$ can be checked by running check_interpolation.py using standard Python. The linked proofs give the earlier certificate checks. The four-site estimate near the endpoint uses the [binary64 error model](replay-five.md). No conclusion here resolves the case of four unrestricted sites at $1/2$.
