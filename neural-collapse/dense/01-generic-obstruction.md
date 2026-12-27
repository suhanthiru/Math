# 1 · Exact within-class collapse is generically obstructed at settled constant-step training

**AI-assisted research draft.** Analytical result for actual finite-width networks, independent of any gate initialization. It does not suppose the limit lies in the interior of an activation region. It is conditional on settling, and says nothing yet about a trajectory with permanently nonvanishing update noise.

## Model and metrics

For balanced labelled data with K ≥ 3, n ≥ 2 samples per class, consider a finite-width, fully connected, bias-free network $h_i=[Ax_i]_+$, $z_i=Wh_i$. All entries of both layers train by ordinary mean softmax cross-entropy. Use zero buffers. The theorem allows arbitrary initial parameters. Distinguish (i) a positive-probability event, (ii) high probability at finite width and (iii) probability one conditional on interpolation. No preassigned gates, label-dependent masks or weight tying. Generic data will mean a joint density on all training inputs, a different condition from generic initialization. Structured data can give sharp counterexamples. Fixed-step SGD with or without heavy-ball momentum, SGDW, and bias-corrected AdamW with positive epsilon are primary. Distinguish full batches, minibatches and vanishing steps.

Let E be the sample-by-feature matrix of within-class deviations, M the K-by-feature matrix of centered class means and C the class-centering projector. At finite nondegenerate limits, exact NC1 is E=0, NC2 is $MM^\top=cC$ for c>0 and raw NC3 is $W=bM$ with b>0. Also track the dimensionless defects $R=\|E\|_F^2/(n\|M\|_F^2)$, $D=\|MM^\top/\|MM^\top\|_F-C/\sqrt{K-1}\|_F$, $U=\|W/\|W\|_F-M/\|M\|_F\|_F$ and U after centering W. Exclude zero-feature or zero-classifier degeneracies. Angular alignment alone and projected scatter are weaker. At divergent scale state explicitly which relative properties are being tested.

## Setting and claim

Use the bias-free two-layer network, labels and metrics above, finite data, finite width and positive decay on every first-layer weight. Set the ReLU derivative at zero to zero. Train both layers by minibatch mean softmax cross-entropy with **fixed positive step**. The minibatches can follow any sequence from a finite collection, including full batches, sampling with replacement, and reshuffling. The following choices use the conventions in [the original methods](../methods.md).

- Heavy-ball SGD with coupled L2 or decoupled SGDW, $0\le\mu<1$.
- Bias-corrected AdamW with $\epsilon>0$, $0\le\beta_1,\beta_2<1$ and $\beta_1\le 1-\sqrt{1-\beta_2}$. This includes $(0.9,0.999)$.

**Theorem 1.** For Lebesgue-almost every training input array in $(\mathbb R^d)^{Kn}$, consider **any** initialization and any such batch sequence. Assume the parameters stay bounded and their successive increments tend to zero. For momentum SGD or SGDW with $n\ge2$, and for AdamW with $n\ge3$, no accumulation point has all examples equal within each class in the hidden layer and at least one nonzero feature. In particular if the minimum training margin stays bounded below by a positive constant eventually, then $\liminf_t R_t>0$. No open-set or probability-one basin of **joint exact** NC1–NC3 is possible under these conditions. Parameter convergence is sufficient but unnecessary.

This concerns exact collapse and gives no universal numerical size for the gap. A continuous Gaussian mixture qualifies. A sphere, duplicated examples, or an exact symmetry may violate joint absolute continuity. Generic data and generic initialization are distinct. This statement is independent of the latter. No claim about a new result relative to all published work is intended.

## 1. From settled increments to a valid limiting gradient

Take any sequence $t_l\to\infty$ on which $\theta_{t_l}\to\theta_*$. Every fixed integer time shift has the same parameter limit. All gradients are bounded because inputs and parameters are bounded. By subsequences there are limits on every shifted time for gradients and buffers, and constant choices of batch and binary masks at each shift. A diagonal subsequence suffices since the shifts are countable. The limit is a bounded two-sided orbit in gradient and moment coordinates over a fixed parameter. Bias corrections tend to one. Zero preactivations may retain distinct limiting masks.

For coupled SGD, the limiting velocity is zero, hence the limiting data gradient is $-\lambda\theta_*$. For SGDW the limiting velocity is $-\lambda\theta_*$, so the data gradient is $-(1-\mu)\lambda\theta_*$. These equations hold at every shift.

For AdamW work coordinate by coordinate. On the limiting orbit write $s_t=\sqrt{v_t}$, $m_t$ for the moments after observing $g_t$, and $c=-\lambda\theta_*$. Then

$$
m_t=c(s_t+\epsilon),\qquad
(1-\beta_1)g_t=c[s_t-\beta_1s_{t-1}+(1-\beta_1)\epsilon],\qquad
s_t^2=\beta_2s_{t-1}^2+(1-\beta_2)g_t^2.
$$

The bracket is strictly positive since $\beta_1\le\sqrt{\beta_2}$. Thus if $c=0$ then $g_t=0$ and the bounded two-sided orbit has $s_t=0$. Otherwise all $g_t$ have sign $c$.

For $s_t\ne s_{t-1}$ put
$$
Q_t=\frac{|g_t|-s_t}{s_t-s_{t-1}}
=\frac{\beta_2}{1-\beta_2}\frac{s_t+s_{t-1}}{|g_t|+s_t}
\ \ge\ \frac{1}{\sqrt{1-\beta_2}}-1
\ \ge\ \frac{\beta_1}{1-\beta_1}.
$$
The first bound uses $|g_t|\le s_t/\sqrt{1-\beta_2}$. When $\beta_2=0$ one also has $\beta_1=0$ and the relation $|g_t|=s_t$ gives the conclusion directly, including when the displayed quotient has a zero denominator. Comparing the first moment equation for $m_t$ above with $s_t/(s_t+\epsilon)$ gives

$$
|c|\ \begin{cases}\ge s_t/(s_t+\epsilon),&s_t\ge s_{t-1},\\
\le s_t/(s_t+\epsilon),&s_t\le s_{t-1}.
\end{cases}
$$

Indeed $|c|=|g_t|/[s_t+\epsilon+\beta_1(s_t-s_{t-1})/(1-\beta_1)]$, and subtraction has the claimed sign by the bound on $Q_t$. At equality $s_t=s_{t-1}$ one has $|g_t|=s_t$. Take time translates approaching the supremum of $s$, and a subsequential limit of the two adjacent values. In that limit the first inequality applies. At the infimum use the second one. Strict increase of $s/(s+\epsilon)$ forces supremum and infimum to coincide. Thus $g_t$ is constant and
$$
-\lambda\theta_*=\frac{g}{|g|+\epsilon}.
$$
This derives the stationary identity without assuming convergence of the ReLU masks or of the gradients. The argument is separate from the smooth fixed-point analysis of [Su, Chen & Liu](https://arxiv.org/abs/2611.11526).

## 2. A generic linear-algebra obstruction

Suppose an accumulation point has exact within-class equality and pick a nonzero feature coordinate. Write $a$ for its first-layer weight vector. At a fixed shift on the orbit, each sample in class $k$ has the same logit vector, so its backpropagated scalar before the ReLU derivative is constant within that class. Thus the limiting data gradient for this neuron is in the span of the **masked class sums** $y_k=\sum_i b_{ki}\sigma_{ki} x_{ki}$ where $b_{ki}$ are nonnegative batch multiplicities and $\sigma_{ki}\in\{0,1\}$ are limiting binary gates. Omit classes with all coefficients zero. There are only finitely many patterns.

Separate the retained classes into $p$ with strictly positive hidden value and $q$ with zero hidden value. Denote the corresponding matrices of sums by $Y$ and $Z$. In each positive class all masks are one, and $a$ is orthogonal to each of its $n-1$ independent sample differences $x_{ki}-x_{kn}$, $i<n$. In each retained zero class every sample with selected mask one has limiting preactivation zero. Hence $Z^\top a=0$. A row whose retained classes are all zero is impossible: its gradient is orthogonal to $a$ whereas the stationary equations force strictly negative inner product for $a\ne0$. Thus $p\ge1$.

For a fixed pattern the active sums, inactive sums, and $p(n-1)$ difference vectors $D$ of positive classes have jointly absolutely continuous coordinates. Within each positive class the nonnegative weighted sum has positive total coefficient, and together with the differences gives an invertible linear change of variables. Within each retained zero class a nonzero weighted sum extends to a linear coordinate system. These properties hold simultaneously outside a null set over the finite patterns. No probabilistic independence assumption is used.

For the momentum methods the limiting vector $a$ lies in
$$
\mathcal V=\operatorname{span}(Y,Z)\cap\ker Z^\top
=\operatorname{span}(P_{\ker Z^\top}Y).
$$
Its dimension is at most $p$. For almost every $D$ at fixed $Y,Z$, the map $D^\top$ is injective on $\mathcal V$ because $p(n-1)\ge p$. This contradicts $D^\top a=0$.

For AdamW put $f(t)=t/(|t|+\epsilon)$ entrywise. Its derivative is continuous and strictly positive everywhere. Absorbing signs and scalar factors into the coefficients, some $u\in\mathbb R^p,v\in\mathbb R^q$ satisfy
$$
a=\lambda^{-1}f(Yu+Zv),\qquad Z^\top f(Yu+Zv)=0.
$$
If $q\ge d$ then $Z$ has full row rank generically, impossible. Otherwise $Z$ has full column rank generically, and the derivative of the second equation in $v$ is $Z^\top \operatorname{diag}(f')Z\succ0$. Thus the solution set has countably many local $C^1$ charts of dimension $p$ (including the vacuous $q=0$ case). Restrict to $a\ne0$. The constraint $D^\top a=0$ has derivative onto $\mathbb R^{p(n-1)}$ in $D$ for fixed nonzero $a$. Its incidence set in each chart times the space of D has dimension at most $\dim(D)+p-p(n-1)$, strictly less than $\dim(D)$ if $n\ge3$. Its projection to D has measure zero, since countably many locally Lipschitz maps from smaller-dimensional charts have null images. Equivalently take $Y,Z$ as extra free coordinates throughout. This contradicts the generic differences condition.

Finally, if $R_t$ has a subsequence tending to zero, bounded parameters bound the between-class trace, so the within-class trace tends to zero along that subsequence. A positive uniform margin and bounded readout prevent vanishing features. Compactness yields the excluded accumulation point. This proves the claim.

## Limits and next tests

The argument does not apply to a limiting Clarke gradient with arbitrary real gates substituted by fiat, to activation penalties, or to divergent or perpetually oscillating training. The fixed step is used to pass from small increments to a stationary equation. It does not show that an actual random trajectory settles. The $n=2$ AdamW dimension count alone is inconclusive.
