# A copy-independent normalized margin inside a Werner undistillability interval

28 December 2026. **Research draft awaiting independent review.** Analytic reduction, with one external input for the numerical range. The proof gives a quantitative consequence of all-copy undistillability at **any** NPT Werner parameter. It makes no extension of an undistillability threshold. In particular, it does not prove the all-copy qutrit endpoint.

## 1. Result

Use $d\ge3,\ 0\le t=-\alpha\le1/2,\ z=t/(1-t)$, and write
$$
 S_z=(1+z)I-zF=\frac{I-tF}{1-t},\qquad
 Q_z(C)=\langle \operatorname{vec}C,(S_z^\Gamma)^{\otimes n}\operatorname{vec}C\rangle
       =\frac{q_t(C)}{(1-t)^n}.
$$
Here $F$ is the swap, $\Gamma$ is partial transpose on the second party, and $q_t(C)=\sum_J(-t)^{|J|}\|\operatorname{Tr}_J C\|_F^2$. Define $p=\|C\|_F^2,\ l=\|C\|_1^2$ with 1-norm the nuclear norm. The scalar $Q_z$ is normalized so a product of rank-one orthogonal projectors has value one.

Suppose that the Werner state proportional to $I-TF$ in dimension $d$ is undistillable for every copy count, where $1/d<T\le1/2$. Put
$$
 Z=\frac{T}{1-T},\qquad \rho=\frac{dT-1}{d-T}>0,\qquad r=\frac1{d-1}.
$$
Whenever $0\le y\le z\le Z$ and $Z-z\ge T(Z-y)$, the following holds for every $n\ge1$ and every complex matrix of rank at most two on $n$ copies:
$$
                         \boxed{Q_z(C)\ge\rho\, Q_y(C).}              \tag{1}
$$
In fact $S_z^{\otimes n}-\rho S_y^{\otimes n}$ can be prepared, up to positive scaling, from at most $n$ copies of the given source state by local operations and shared randomness.

For $0\le z<Z$, let $k\ge0$ be the least integer with $Z-z\ge T^k(Z-r)$, and set $u=\max(0,Z-(Z-z)/T^k)$. Then $0\le u\le r$ and
$$
 \boxed{\quad Q_z(C)\ge \rho^k [p-u(l-p)]\ge \rho^k(1-u)p .\quad}      \tag{2}
$$
This follows by $k$ steps of (1), at each step decreasing the parameter $a$ to $\max(0,Z-(Z-a)/T)$, and applying (2) of [sharp-ppt-margin.md](sharp-ppt-margin.md) at the last step. Indeed $u/(1+u)\le 1/d$. Thus the normalized margin stays bounded away from zero **uniformly in the copy count** for every fixed parameter in the open interval. For $z\in(r,Z)$ one may use the continuous lower bound
$$
 Q_z(C)\ge (1-r)\rho
    \left(\frac{Z-z}{Z-r}\right)^{\log(\rho)/\log(T)}p .
$$
Here the ceiling in the choice of $k$ loses at most one factor $\rho$.

There is also a statement entirely about preparation. Taking $m\ge1$ such that $Z-z\ge T^m Z$, the positive operator
$$
                          S_z^{\otimes n}-\rho^m I                     \tag{3}
$$
is preparable from the source up to scaling. Telescope the one-step differences with coefficients $1,\rho,\ldots$, stopping at zero. Further steps at zero are allowed. Thus (3), when normalized by its trace, is itself undistillable at every copy count. This last assertion uses the common preparation source for all terms. It does not require convexity of the full set of undistillable states.

## 2. Random grouping of sites

For a Werner state $W_D(v)$ proportional to $I-vF_D$ on a pair of $D$-dimensional systems, the expectation of $-F_D$ is $(Dv-1)/(D-v)$. Embedding each local half of the source into $D\ge d$ with the same isometry, and averaging $U\otimes U$, gives a Werner state with swap expectation $-\rho$. The corresponding coefficient is $(1+D\rho)/(D+\rho)\ge \rho$. A Werner state with swap expectation zero is separable, obtained by averaging orthogonal product vectors. Mixing down to a smaller nonnegative value of the expectation of $-F_D$, or using a separable Werner state whenever $D\rho\le1$, therefore prepares $W_D(\rho)$. For the separable case, the required expectation of $F_D$ is in $[0,1]$, achieved by a product vector with the corresponding squared overlap. This is the embedding and twirling argument of [Faisal, Lemma 1](https://arxiv.org/pdf/2611.34921v2#page=5).

Independently at each of the $n$ sites put it in one of three sets $A,B,C_0$ with probabilities
$$
                    a=z/Z,\qquad b=z-y,\qquad c=1-a-b .
$$
They are nonnegative precisely under the inequalities in (1), since $1/T=1+1/Z$. For each outcome take the positive operator
$$
      \bigotimes_{i\in A}S_Z
          \ \otimes\ (I_B-\rho F_B)
          \ \otimes\ I_{C_0},\qquad
                    F_B=\bigotimes_{i\in B} F_i .                     \tag{4}
$$
The swap $F_B$ exchanges the two composite systems of dimension $D=d^{|B|}$. Thus **one** additional source copy suffices for the entire middle factor when $B\ne\varnothing$. For the empty set this factor is the scalar $1-\rho$. The required number of copies is at most $|A|+\mathbf1_{B\ne\varnothing}\le n$. The unused copies may be discarded. Identities can be prepared locally. The finite average of the unnormalized operators is implementable up to scaling by choosing each normalized branch with probability proportional to its old probability times its trace.

Now average (4) by linearity. Independence gives exactly
$$
 \begin{aligned}
  (aS_Z+(1-a)I)^{\otimes n}
   -\rho\,(aS_Z+bF+cI)^{\otimes n}
       &=S_z^{\otimes n}-\rho S_y^{\otimes n}.
 \end{aligned}
$$
Each factor in the subtracted power has antisymmetric eigenvalue $1+2(z-b)=1+2y$ and symmetric eigenvalue one. This proves the preparation assertion. Equivalently, taking the partial transpose of each local preparation branch gives a positive sum of local congruences of the partial transpose of $n$ source copies. Each congruence preserves the rank-at-most-two restriction of the test vector, proving (1).

For a fixed $n$ the argument only requires undistillability from $n$ copies of the source to get (1)–(2) at this $n$. The all-copy hypothesis is used for uniformity and for undistillability of arbitrary powers of the prepared states.

## 3. Qutrit numbers and scope

Use [Faisal, arXiv:2611.34921v2, Theorem 2(c) and §VII A](https://arxiv.org/pdf/2611.34921v2#page=3) as an external input. This gives $T=543/1579,\ Z=543/1036,\ \rho=25/2097,\ r=1/2$. The all-copy theorem at that $T$ implies
$$
 \frac{q_{17/50}(C)}{(33/50)^n}\ \ge\
 \frac{25}{2097}\left[p-\frac{8924}{17919}(l-p)\right]
       \ \ge\ \frac{224875}{37576143}p .
$$
The last constant exceeds $0.00598$. At every $t\le1629/4787$ one step to $y\le1/2$ is sufficient if $t>1/3$. For every fixed $1/3<t<543/1579$, (2) gives a positive explicit constant. The external certificate for the premise is not audited here. This result addresses the size of the minimum in the known interval. The sharp proposed constant on the unit sphere would be $1-z$, much larger than the displayed example.

With the separate, computer-assisted four-copy proof [four-endpoint.md](four-endpoint.md), the same argument uses $T=1/2,\ Z=1,\ \rho=1/5$ for up to four unrestricted qutrits. For example $t=9/20$ then gives $z=9/11,\ k=2,\ u=3/11$ and a lower bound of $8p/275$ for $Q_z$. This illustration does not use the external all-copy certificate. The method gives no lower bound at $z=Z$ beyond the hypothesis.

## 4. Replay

Run **python -B check_grouped_margin.py** with assertions enabled and the standard library. The script enumerates all three-way assignments for one through six sites and checks all 540 resulting distinct-by-count test cases for the averaged eigenvalue identity using exact fractions. This includes several formal source values to test the algebra, without asserting their undistillability. It also checks the displayed constants. A first test setup mixed the fixed qutrit input with two other test parameters and failed the probability guard. The corrected setup uses the matching source for each boundary tuple. The final log records the passing run.
