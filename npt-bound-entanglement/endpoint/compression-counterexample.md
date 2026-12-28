# A rank-two counterexample to the all-copy compression conjecture

28 December 2026. The statement refuted here is [Conjecture QC of
Mishra and Senthilkumar, Section 1, pinned revision](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/compression-notes/NOTES.md#L45-L75).
The counterexample has **positive** Werner value. The four-copy and
all-copy endpoint inequalities remain open in this work.

## Statement and construction

Use $M(X)=X-\tfrac12\operatorname{Tr}(X)I$ and
$q_n(C)=\langle C,M^{\otimes n}C\rangle_F$.
For a unit vector $w\in\mathbb C^3$ let $P_s$ act as $I-ww^*$
at site $s$ and as identity elsewhere. QC asserts that some
choice of $s,w$ satisfies $q_n(C)\ge q_n(P_s C P_s)$ for each
rank-at-most-two matrix. We give an integer matrix on 32 qutrits with
$$
 \operatorname{rank} C=2,\quad \|C\|_F^2=8192,\quad
 q_{32}(C)=\frac{417}{2048},\qquad
 q_{32}(P_s C P_s)-q_{32}(C)>\frac1{12}
 \quad\text{for every }s,w.                                      \tag{1}
$$

Index the 32 sites by five-bit strings. For each site $i$ and
$t\in\{0,1\}$ make a binary word
$h_j=i\cdot j+t\bmod 2$, using the dot product over $\mathbb F_2$.
For $b=0,1$ put
$$
 x_j(i,t,b)=h_j,\quad y_j(i,t,b)=1-h_j\quad(j\ne i),\qquad
 x_i(i,t,b)=y_i(i,t,b)=
    \begin{cases}t& b=0,\\2& b=1.\end{cases}
$$
Form the unnormalized vectors and matrix
$$
 u_b=\sum_{i,t}|x(i,t,b)\rangle,\qquad
 v_b=\sum_{i,t}|y(i,t,b)\rangle,\qquad C=u_0v_0^*+u_1v_1^* .        \tag{2}
$$
Distinct affine binary words in this list have distance 16 or 32.
Changing at most one coordinate of each cannot cause collisions.
Also the two values of $b$ are distinguished by occurrence of the
letter 2. Both column Gram matrices are $64 I_2$, proving the rank
and norm in (1). The two singular values are both 64.

The choice of words has a simple purpose. Terms pairing the same
$(i,t)$ in the two sums over words give a plane projector on site i
times a rank-one spectator on the other sites. Each has zero energy.
At site i the two projectors for $t=0,1$ have different planes.
Compressing to a common plane cannot preserve both zeros. On the other
hand different binary words have many positions where local
matrix-unit contractions cost a factor $1/2$ or vanish. Below we
include the contributions of **all** cross terms exactly.

## Integer contraction

Write $E_{ab}=|a\rangle\langle b|$. The doubled one-site pairing is
$$
  K(ab,cd)=2\langle E_{ab},M(E_{cd})\rangle
            =2\delta_{ac}\delta_{bd}-\delta_{ab}\delta_{cd}.        \tag{3}
$$
For site s let $C_{ij}$ be the corresponding blocks, and put
$Q_{ij,kl}=2^{31}\langle C_{ij},M^{\otimes31}C_{kl}\rangle$.
Rows and columns are ordered $00,01,02,10,11,12,20,21,22$.
The following is the same matrix for each of the 32 sites, with
$a=2352578623,\ b=106971137,\ c=4554752,\ d=2147483650,\ e=4294967296$.
$$
 Q=\begin{pmatrix}
 a&1&0&1&61&0&0&0&d\\
 1&b&0&-1&1&0&0&0&0\\
 0&0&c&0&0&0&0&0&0\\
 1&-1&0&b&1&0&0&0&0\\
 61&1&0&1&a&0&0&0&d\\
 0&0&0&0&0&c&0&0&0\\
 0&0&0&0&0&0&c&0&0\\
 0&0&0&0&0&0&0&c&0\\
 d&0&0&0&d&0&0&0&e
 \end{pmatrix}.                                                   \tag{4}
$$
For reproducibility, this finite calculation can be done as follows.
Generate all 8192 dyads $xy^*$ from (2), identifying x,y with
basis words. For each site s and ordered pair $(x,y),(z,r)$ of
dyads, add $\prod_{j\ne s}K(x_j y_j,z_j r_j)$ to entry
$Q_{x_s y_s,z_s r_s}$. Equation (3) permits grouping by the locations
and orientations of off-diagonal units outside s. Only equal patterns
interact. Each overlap of diagonal units contributes $+1$ for a
match and $-1$ for a mismatch. Multiplying (4) by the last local
pairing gives
$$
                 2^{32}q_{32}(C)=
             2\operatorname{Tr}Q-\sum_{i,j}Q_{ii,jj}=874512384 .
$$

## All complex directions

Set $h=w^*w,\ P=hI-ww^*$. For a unit vector the local doubled
pairing after compression is
$2P_{ik}P_{lj}-P_{ij}P_{lk}$ on $E_{ij},E_{kl}$, since
$P^2=P$ at $h=1$. Therefore the polynomial
$$
 \sum_{i,j,k,l} Q_{ij,kl}
 \left[h^2 K(ij,kl)-2P_{ik}P_{lj}+P_{ij}P_{lk}\right]              \tag{5}
$$
equals $2^{32}\Delta_s(w)$ at unit w, for
$\Delta_s(w)=q_{32}(C)-q_{32}(P_s C P_s)$. In the monomial list
$m=(w_0^2,w_0w_1,w_0w_2,w_1^2,w_1w_2,w_2^2)^T$, (5) is $m^*D m$
with
$$
 D=\begin{pmatrix}
 -1496285243&2&0&1&0&0\\
 2&1498644364&0&2&0&0\\
 0&0&-3411345416&0&4&0\\
 1&2&0&-1496285243&0&0\\
 0&0&4&0&-3411345416&0\\
 0&0&0&0&0&-4258529288
 \end{pmatrix}.
$$
For $p_j=|w_j|^2$, the elementary bound
$2|m_jm_k|\le |m_j|^2+|m_k|^2$ gives the upper bound
$$
 -1496285240(p_0^2+p_1^2)+1498644368p_0p_1
 -3411345412(p_0+p_1)p_2-4258529288p_2^2.
$$
Using $p_0^2+p_1^2\ge(p_0+p_1)^2/2$ and
$p_0p_1\le(p_0+p_1)^2/4$, this is at most
$-373481528(p_0+p_1+p_2)^2$. Hence
$$
 \Delta_s(w)\le-\frac{46685191}{536870912}<-\frac1{12}.
$$
This proves (1) uniformly. For the rescaled matrix $C/64$, both
singular values are one and all energies divide by 4096.

## Reproduction

Run with ordinary Python 3.10 or newer and assertions enabled. No
external data, libraries, or large tensors are needed.

    python -B check_qc.py
    python -B audit_qc.py

The first script uses qc_codes.py. It evaluates (4) by grouping,
checks q independently from full dyads, and assembles D via the row
and column identity in the cited Proposition 1. The independent
audit regenerates the two frames, scans all 33,558,528 unordered
dyad pairs including repetitions by bit masks, and uses (5) directly.
It verifies strict diagonal dominance with positive diagonal after
subtracting $2^{32}h^2+13500000000(p_0-p_1)^2$ from $-12m^*D m$.
The minimum row surplus is 160455584. Both checks use integer or
rational arithmetic throughout the sign test.

In particular the implication of QC for an inductive proof cannot
be used at every n. This example gives no negative Werner value and
says nothing against the conjectured nonnegativity of that value.

## Additional check of the margin

Run python -B verify_margin.py with check_qc.log present. It checks the quartic identity by treating the vector and its conjugate as independent variables. The three coordinate vectors and their three pairwise sums span the symmetric square after taking tensor squares. Testing all 36 pairs therefore verifies every coefficient. Rational arithmetic then checks the stronger uniform margin in (1).
