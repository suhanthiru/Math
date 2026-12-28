# 210 · No settling assumption for the full-batch SGD controls

The proof below does not require the weights to settle down. This bound holds for **any width, any initialization and an arbitrary sequence of changing activation masks** from actual full-batch training. It applies to intervals of correct classification and hence to the entire tail of a fit. It gives a time-integrated statement. A single observation can have a smaller scatter ratio.

## 210.1. Statement

Use three classes of two examples each with unit norms, within-pair products $-.6$ and cross-class products $-.1$. The inputs can have any orientation or ambient dimension realizing this Gram. Use the bias-free dense two-layer model, mean softmax cross-entropy, full-batch coupled momentum SGD, $\mu\in[0,1)$ and constant $\eta>0$. Write $\ell=r\sqrt{2/3}/6$ for decay. Set
$$
 b=\frac{(1+\mu)\eta}{2(1-\mu)^2}.
$$
Use ReLU hidden units with derivative zero at zero and a linear readout. Center the three class sums with $C=I-\mathbf1\mathbf1^\top/3$. In particular $\Delta$ sums squared feature differences over the three pairs, $S$ has their sums as rows and $V=\|CS\|_F^2$. The scatter is $R=\Delta/V$ where defined.

**Theorem 210.** On every interval of updates $t=s,\ldots,T-1$ with all true labels weakly maximal, there are constants $p>0,\nu>0$ and a nonnegative quadratic energy $\mathcal E$ depending on the method and table row such that
$$
 \mathcal E_T+\nu\sum_{t=s}^{T-1}\|\theta_t\|^2
 \le\mathcal E_s+p\sum_{t=s}^{T-1}(\Delta_t-c_0 V_t). \tag{210.1}
$$
The following choices of $c_0$ are valid. The illustrated steps attain the indicated b. Smaller positive steps at fixed momentum are covered as well.

| $r$ | $b$ at most | Example $(\mu,\eta)$ | Guaranteed $c_0$ |
|---|---:|---|---:|
| .98 | .06 | plain, .12 | 1.24 |
| .93 | .06 | plain, .12 | .56 |
| .98 | 1.14 | .9, .012 | .42 |
| .93 | 1.14 | .9, .012 | .03 |

If the network is eventually correct even allowing ties then it stays bounded. If $\Delta_t\le c_0 V_t$ throughout a late tail then all the weights vanish exponentially. More precisely, on any fit with margins eventually bounded below by a positive constant,
$$
 \liminf_{L\to\infty}\ \inf_{s\ge s_0}
 \frac{\sum_{t=s}^{s+L-1}\Delta_t}{\sum_{t=s}^{s+L-1} V_t}>c_0
 \tag{210.2}
$$
for $s_0$ sufficiently late. This is a V-weighted average of the instantaneous ratios. In particular $R_t\to0$ is impossible. The steps and rates are exactly those of the experiments. The lower bounds are sufficient values. Their difference between plain and momentum training need not equal a difference in actual outcomes.

The same results apply to SGDW upon replacing the penalty and momentum by $(1-\mu)\lambda_D$ and $\mu(1-\eta\lambda_D)$ in the second-order position recurrence whenever they meet the stated conditions. No corresponding adaptive extension is used here.

## 210.2. A one-step identity

For any positive definite metric P write $\langle\cdot,\cdot\rangle_P,\|\cdot\|_P$ for its inner product and norm. Put $x=\theta_t$, $v=\theta_t-\theta_{t-1}$ and $v^+=\mu v+\eta(F-\ell x)$ with F the current data descent force. For a table row let $b_*$ be its maximum b. Define
$$
 k=\frac{b_*}{1-2b_*\ell},\quad A=\ell(1+k\ell),\quad
 \mathcal Q_P=\langle x,F\rangle_P+k\|F\|_P^2-A\|x\|_P^2 ,
$$
$$
 \mathcal E_P(x,v)=
 \frac{1+2k\ell}{2\eta}
 \left((1-\mu)\left\|x+\frac{\mu}{1-\mu}v\right\|_P^2+
       \frac{\mu}{1-\mu}\|v\|_P^2\right).
$$
Then $\mathcal E_P^+-\mathcal E_P\le\mathcal Q_P$. To see this put $g=F-\ell x$. The right side is $(1+2k\ell)(\langle x,g\rangle_P+b_*\|g\|_P^2)$. Replacing $b_*$ by b can only decrease it. Substitute $\eta g=v^+-\mu v$. The identity
$$
 \|v^+-\mu v\|_P^2=(1-\mu)(\|v^+\|_P^2-\mu\|v\|_P^2)
                       +\mu\|v^+-v\|_P^2
$$
leaves the energy difference plus $(1+2k\ell)b\mu\|v^+-v\|_P^2/\eta^2$. All comparisons are pointwise. There is no extension of the current smooth loss across the next gate change.

## 210.3. A metric adapted to the six input vectors

Let X have the six sample rows, $D_0$ map each pair of scalar activations to its difference and $S_0$ to its sum, and $C=I-\mathbf1\mathbf1^\top/3$. Decompose
$$
 G=XX^\top=G_d+G_s,\qquad
 G_d=.8D_0^\top D_0,\qquad G_s=.3 S_0^\top C S_0 .
$$
These are 1.6 and .6 times orthogonal projectors of ranks three and two. Use their corresponding input-space eigenspaces of $X^\top X$. The incoming metric P on a neuron is $p_d I$ and $p_s I$ on these two spaces, respectively, and identity on the null space. The readout metric is identity. Take the orthogonal sum across neurons.

Here are all chosen coefficients, in table order. They were selected in the numerical search and verified separately. Strictness is important for the $\nu$ term.

| $r$ | $b_*$ | $p_d$ | $p_s$ | $p$ | $\zeta$ |
|---|---:|---:|---:|---:|---:|
| .98 | .06 | 1.076 | 1.123 | .03746 | .888 |
| .93 | .06 | .948 | 1.037 | .03271 | 1.028 |
| .98 | 1.14 | .998 | .6545 | .05691 | 1.201 |
| .93 | 1.14 | 1.27 | .715 | .126 | .955 |

For a neuron write a for incoming weights, w for the readout, I for the positive preactivations and $h=X_I a$ for the positive activation vector. Take Y to be the matrix of true one-hots minus predicted probabilities on I, **divided by six**. Let $Y_0$ be the same matrix at uniform probabilities. Then
$$
 F_a=X_I^\top Yw,\qquad F_w=Y^\top h .
$$
For each neuron add $\zeta h^\top(Y_0-Y)w$ to its contribution to $\mathcal Q_P$. Summed over neurons this is nonnegative by monotonicity of softmax applied to the full logits and zero. The added term need not be nonnegative for a single neuron. This use of a common residual across the entire layer strengthens the estimate.

For fixed a and w the resulting bound to be checked is convex in Y. On an interval of weak correct classification the probability of the true class is at least each of the others. In the probability triangle this region has exactly four corners, the point mass on the true class, the two equal splits with a wrong class and the uniform distribution. It therefore suffices to check the modified inequality at all $4^{|I|}$ combinations, without imposing consistency between probabilities on different examples. Empty masks contribute $-A\|(a,w)\|_P^2$. All six inputs cannot be active since they sum to zero.

## 210.4. The finite matrix inequalities

In this subsection restrict both axes of each six-by-six matrix to I. Define
$$
 G_+=p_dG_d+p_sG_s,\quad
 N=(G_d/p_d+G_s/p_s)^{-1},\quad
 D=D_0^\top D_0,\quad V_0=S_0^\top C S_0 .
$$
Here D and $V_0$ are formed **before** restriction. Every proper principal submatrix of G is positive definite, so N is defined. At fixed h and w the largest possible value of
$\langle a,P X_I^\top Yw\rangle-A\|a\|_P^2$ subject to $X_I a=h$ is
$$
 h^\top NGYw-Ah^\top Nh+
 \frac{w^\top Y^\top(G_+-GNG)Yw}{4A}.
$$
Indeed, in variables $P^{1/2}a$ split into the minimum norm solution and the kernel of $X_I P^{-1/2}$. The quadratic on the kernel maximizes by completing a square. Inactive inequalities were dropped, making this an upper bound.

Put
$$
 B=A I_3-Y^\top[kG_++(G_+-GNG)/(4A)]Y,\qquad
 J=(I+NG)Y+\zeta(Y_0-Y).
$$
After subtracting $p(\Delta-c_0 V)$ for this neuron, the expression is bounded by
$$
 -w^\top B w+h^\top Jw-h^\top[A N+p(D-c_0V_0)-kYY^\top]h.
$$
For each vertex we verify $B\succ0$. Maximizing over w leaves $-h^\top T h$ where
$$
 T=A N+p(D-c_0 V_0)-kYY^\top-JB^{-1}J^\top/4 .
$$
Set positive off-diagonal entries of T to zero. The resulting matrix is positive definite in all cases. Since $h\ge0$, this is sufficient and does not apply a positive-orthant test to unrestricted signed activations. For nonzero $(a,w)$ the inequality is strict, including at $h=0$ by the preceding square completions. Compactness of the unit sphere intersected with each closed mask cone, homogeneity and the finite vertex list give one common strict slack $\nu\|(a,w)\|^2$. The same bound applies in any null dimensions by the independent negative cost. Sum over neurons, discard the nonnegative total added term and use §210.2. This proves (210.1).

**Exact calculation.** [spread_cert.py](spread_cert.py) replaces k in the positive force square by an upper rational and A in the subtracted term by a lower rational. Both come from lower and upper integer square-root bounds on $\ell$ with spacing $10^{-14}$. The rational comparisons take place before either square completion. The calculation uses exact rational matrices throughout and tests successive leading principal determinants. Permuting classes with their readout labels and swapping members reduces the nonempty proper masks to eight types. The [6,800 checks](logs/spread_cert.csv) comprise 1,700 vertex tests per row. Minimum pivots in the first and second matrix tests exceed .084 and .00015 respectively. The decimal pivot columns are for reporting only.

**Independent calculation.** [spread_second.py](spread_second.py) constructs five-dimensional unit inputs from a triangular class component and three private signed coordinates. It forms the full eight-dimensional position and force forms directly at the irrational decay with outward rounding. It uses **every** labeled nonempty proper mask. It uses five preactivations as coordinates, retaining all active ones, eliminates all unrestricted variables together, and checks the remaining form on nonnegative activations. The [46,112 checks](logs/spread_second.csv) all have elimination pivots above $10^{-6}$. This count is $4(5^6-4^6-1)$. The two implementations use different variable eliminations and separate parameter tables. Use Python with assertions and python-flint 0.9.0 and run `python spread_cert.py` and `python spread_second.py`. The numerical search need not be repeated.

## 210.5. Uniform control over a correct tail

To see boundedness use the unweighted identity of §210.2. At each observation $\langle x,F\rangle\le2\log 3$ by the softmax entropy formula. With inactive rows replaced by zeros, write $R_i$ for the unscaled residual on each input for a given neuron. The squared Frobenius norm of its rectangular force block is at most
$$
 \frac1{36}\sum_{\text{pairs }(i,j)}
 \left(.8\|R_i-R_j\|^2+.3\|R_i+R_j\|^2\right)
 \le \frac{3(.85)}{36}.
$$
For the first inequality drop the centering projector from $G_s$. For the second test the four corners on each member. Up to exchanging members and wrong labels the possibilities for two nonzero residuals are two uniform, a uniform and a half split, the same half split twice or different half splits. Their values are at most .85, attained by different half splits. With either residual zero the bound follows immediately. Convexity gives the inequality everywhere in the allowed polygon.

Thus $\|F\|^2\le(2.55/36)\|x\|^2$ independent of width. For the four choices $k<1.64$ and $A>.126$, so
$$
 \mathcal E_{I,t+1}-\mathcal E_{I,t}\le 2\log3-\delta\|\theta_t\|^2
$$
for some fixed $\delta>0$. Since $\mathcal E_{I,t}\le C(\|\theta_t\|^2+\|\theta_{t-1}\|^2)$, summing two successive updates and using $\mathcal E_{I,t}\ge\mathcal E_{I,t+1}-2\log3$ yields a strict two-step contraction up to a constant. This proves boundedness. If instead using (210.1) and $\Delta_t\le c_0V_t$ eventually, the same argument with no constant gives exponential decay.

Finally a uniform positive lower margin m implies $\|W\|_F\sqrt V\ge4m$ by summing the six correct centered logits. Hence V is bounded below on a tail. Also $V\le T\le\|A_{\rm in}\|_F^2$ because for each neuron the nonempty pair sums are inner products with sums of the active input vectors in each pair. These sums have norm at most one and pairwise nonpositive inner products. Weighting them by their nonnegative activations summed per pair and applying Cauchy–Schwarz gives the claim. Divide (210.1) by the sum of V on a long interval and use the bounded starting energy. This gives (210.2), even with a strict improvement $\nu/p$ over $c_0$. At no point is convergence of the positions, probabilities or masks used. $\square$
