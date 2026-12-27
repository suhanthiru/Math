# Methods, measurements and controls

The [initial plan](plan.md), [follow-up plan](followup.md) and [fresh-seed plan](validation_plan.md) document the order of decisions. The files are contemporaneous local notes, without external preregistration. Training uses Python and NumPy, CPU float64, one BLAS thread per worker. There is no hyperparameter selection on the primary geometry outcomes.

## Reproduction target and scope

Following [Papyan, Han & Donoho](https://arxiv.org/abs/2008.08186), we track the geometry after training error first vanishes. We reproduce a small balanced classification setting and check how regularization and optimizer choice affect terminal geometry. [Hong & Ling, §3](https://www.jmlr.org/papers/volume27/24-1429/24-1429.pdf) include a four-cluster Gaussian feasibility study and a separate two-class SGD study with activation regularization. Here four classes make the simplex test nontrivial. We use weight penalties on both layers and a constant step. [Zhao et al., §3](https://arxiv.org/pdf/2602.16642) compare multiple optimizers and decay placements on deeper networks. This is a small independent experiment inspired by those comparisons. It does not replicate their numerical tables or test a claim about generalization.

## Data and training

For each seed, independently draw 16 examples per class $k=1,\dots,4$ with $x=e_k+0.35z$, $z\sim N(0,I_d)$, using $d=96$ unless specified. No data normalization on the Gaussian sets. Hidden features are $h=\max(0,Ax)$ in 64 dimensions. Logits are $Wh$, with no biases, normalization layers, augmentation or dropout. Initialize entries independently with $A_{ij}\sim N(0,2/d)$, $W_{ij}\sim N(0,1/64)$, specifying variances. The code stores both matrices transposed. A NumPy SeedSequence splits each seed into data, initialization, training permutation and restart permutation streams. All arms share the corresponding streams. An epoch is a fresh random permutation partitioned into four batches of 16. The full-batch variant uses 64 examples per update. It matches update count and processes four times as many examples.

Let $g$ be the mean minibatch cross-entropy gradient. Coupling replaces $g$ by $g+\lambda\theta$ before building any buffers. Decoupling scales $\theta$ by $1-\eta\lambda$ before subtracting the update, with no penalty in the buffers. Both layers receive decay. For momentum SGD use $v^+=0.9v+g$ and subtract $\eta v^+$. For Adam use exponential averages of $g$ and $g^2$ with betas 0.9 and 0.999, bias-correct both and subtract $\eta\hat m/(\sqrt{\hat v}+10^{-8})$. All buffers start at zero. The derivative of ReLU at zero is set to zero. No clipping or schedule.

| Arm | Family | Decay placement | Coefficient |
|---|---|---|---:|
| S0, A0 | momentum SGD, Adam | none | 0 |
| SC, AC | momentum SGD, Adam | coupled L2 | 0.001 |
| SD, AD | SGDW, AdamW | decoupled | 0.001 |
| SD10, AD10 | SGDW, AdamW | decoupled | 0.01 |

SGDW here denotes momentum SGD with gradient-only velocity and a multiplicative parameter decay. A common coefficient need not produce comparable shrinkage across placement or family. For instance the SGD classifier row sum obeys the exact recurrences below.

| Suite | Seeds | Arms and step | Updates per record | Difference from the main comparison |
|---|---|---|---:|---|
| base | 0–19 | all, 0.003 / 0.01 / 0.03 | 4,000 | primary step 0.01 |
| long | 0–19 | all, 0.01 | 40,000 | identical first 4,000 updates |
| fork | 0–19 | all, 0.01 | 4,000 | restart at first strict interpolation of S0 at 0.01 |
| full | 0–19 | all, 0.01 | 4,000 | batch size 64 |
| low | 0–19 | all, 0.01 | 4,000 | input dimension 24 |
| digits | 0–19 | all, 0.01 | 4,000 | four randomly selected [UCI digits](data/README.md), 16 samples per digit |
| calibrated | 0–19 | SD at 0.01, AD at 0.000646536 | 4,000 | fork with common per-step decay factor 0.99999 |
| fresh | 20–99 | SC, SD, AC, AD at 0.01 | 4,000 | frozen Gaussian validation |

These are repeated measures, with some identical prefixes and a repeated SD reference. The seed is the comparison unit. The long suite reruns the same stream and checks every loss/error entry of its prefix. At restart, weights are identical for every optimizer, all buffers are reset, and the new permutation stream is shared. This initial state reflects the S0 warm-up. Some restarts temporarily lose interpolation. The logs record both first zero and the first step after the last error. The 0.01 comparisons in the main, fresh, fork and calibrated suites all occur after the last error. No endpoint runs are discarded.

For the exploratory speed control, on Gaussian seeds 100–104 take the median log loss of the restarted SD run after 500 updates. Use 16 bisections on log step in $[10^{-5},10^{-2}]$ for AdamW with $\lambda=10^{-5}/\eta$. Freeze the last trial ($\lambda=0.015467045$) before testing. The tuning medians in loss units were 0.00858016 for SD and 0.00858144 for AD. The calibration uses the loss only. Matching $\eta\lambda$ controls the immediate decay term, leaving the update directions, optimizer buffers and paths different.

## Measurements

At every update, including initialization, evaluate full-training mean cross-entropy without penalty, and the number of samples whose target score fails to strictly exceed every competitor. Divide the count by 64 to get the error fraction. The loss uses log-sum-exp and, after interpolation, log1p on the sum of wrong-class odds. The first zero-error update is the interpolation time. Geometry is measured on the whole training set on a fixed grid, a grid relative to interpolation, and at the two ends of the first qualifying loss crossing.

Let $M$ have rows $\mu_k-\bar\mu$, let $E$ contain sample residuals $h_i-\mu_{y_i}$ as rows and let $C=I-\mathbf1\mathbf1^\top/K$. Define $S_W=E^\top E/N$, $S_B=M^\top M/K$, $G=MM^\top$. All ratios below are dimensionless.

- **Within and between** are the traces of $S_W$ and $S_B$. The total scatter ratio $R=\mathrm{tr}(S_W)/\mathrm{tr}(S_B)$ can fall because the denominator grows. Absolute within-class scatter is necessary to distinguish that from contraction.
- **NC1** is $\mathrm{tr}(S_W S_B^\dagger)/K$ as in [Hong & Ling, Eq. 3.2](https://www.jmlr.org/papers/volume27/24-1429/24-1429.pdf). If $M=U\mathrm{diag}(s)V^\top$, this equals $\sum_{j:s_j>0}\|Ev_j\|^2/(N s_j^2)$. We retain singular values exceeding $10^{-7}s_{\max}$, equivalent to a relative eigenvalue cutoff of $10^{-14}$ on $S_B$. Every saved dense checkpoint has rank three. [Xu & Liu, §4.3](https://proceedings.mlr.press/v202/xu23k/xu23k.pdf) discuss numerical rank sensitivity. The primary replay separately verifies NC1 with a full covariance pseudoinverse.
- With $\Pi=V_+V_+^\top$ the projector onto the centered means' span, $R_\parallel=\mathrm{tr}(\Pi S_W)/\mathrm{tr}(S_B)$ and $R_\perp=R-R_\parallel$. NC1 ignores $R_\perp$ exactly. At an exact simplex, $\mathrm{NC1}=(K-1)R_\parallel/K$. When the means are anisotropic, NC1 additionally weights directions inversely by between-class variance. Each network uses its own mean span.
- **Simplex defect** $D=\|G/\|G\|_F-C/\sqrt{K-1}\|_F$. It tests both equal centered lengths and equiangularity. $D=0$ exactly when $G$ is a positive multiple of $C$ for nonzero $G$. This is the normalized Gram distance in [Zhao et al., Appendix B, Eq. 5](https://arxiv.org/pdf/2602.16642), omitting the leading $1/K^2$ factor.
- **Row sum** is $\|\mathbf1^\top W\|_2$. The relative shift is $\|(I-C)W\|_F/\|W\|_F$. Raw and centered self-duality defects are the Frobenius distance between unit-Frobenius-normalized $M$ and, respectively, $W$ or $CW$. A common row shift affects the raw diagnostic even though softmax is invariant. The channel names in CSV are rowsum, shift, dual and centered_dual.

For each unpenalized loss target $q$ in 0.1, 0.03, 0.01, 0.003 use the first consecutive correctly classified pair with $L_t\ge q\ge L_{t+1}>0$ and a strict drop. Interpolate each reported metric separately with weight $\log(L_t/q)/\log(L_t/L_{t+1})$. This is a descriptive interpolation between observed weights. It need not equal the metric of interpolated parameters. Checkpoints already below a target require a later valid crossing. [Coverage](tables/coverage.csv) includes empty groups. For instance SC never reached 0.003 within the primary budget, and AD reached it in all 20 runs. No extrapolation. Matched loss does not control margin distributions, time spent near zero error or accrued decay.

Differences are computed within seeds before taking medians. The two-sided interval uses the narrowest symmetric order-statistic pair with binomial coverage at least 95% under independent seed draws from a continuous distribution. For 20 seeds it spans observations 6–15 (95.86%), for 80 it spans 31–50 (96.70%). These are pointwise descriptions, with no adjustment for the multiple exploratory comparisons. Seeds vary data, initialization and permutations jointly. In the digits check the finite training pool is fixed and repeated subsamples can overlap.

### Sensitivity to matching and step size

For the CE 0.01 comparison [crosscheck.py](crosscheck.py) replays both updates bracketing the target for every initial and fresh pair. It uses 45 bisection steps on the straight line between the two parameter vectors and evaluates geometry at the resulting weights. Every bisection point was correctly classified. This is an interpolated parameter vector, whereas the nearest log-loss and first-below alternatives use actual iterates. The [results](tables/crosscheck_summary.csv) give the following counts of fresh pairs with higher $R$ but lower NC1 for AdamW. Interpolating metrics, interpolating weights and using the nearest log-loss iterate each give 9/80. Using the first iterate below target gives 10/80. The reverse ordering occurs in 29, 29, 30 and 33 pairs, respectively.

The table below compares AdamW with coupled SGD in the initial 20 seeds. Entries are medians of paired differences at update 4,000. The high step led to temporary errors after the first zero in 18/20 **coupled Adam** runs, a separate comparator. All 18 recovered. No such relapses occurred in these initial AdamW and coupled SGD comparisons.

| Setting | Difference in $R$ | Difference in NC1 | Difference in $D$ | Higher $R$, lower NC1 |
|---|---:|---:|---:|---:|
| Step 0.003 | −0.1724 | −0.0246 | −0.0143 | 1/20 |
| Step 0.01 | +0.1862 | −0.0075 | +0.0014 | 20/20 |
| Step 0.03 | +0.7146 | +0.0247 | +0.0147 | 0/20 |
| Common start, 0.01 | +0.1273 | −0.0114 | −0.0152 | 20/20 |
| Full batch, 0.01 | +0.3443 | −0.0092 | −0.0066 | 19/20 |
| Dimension 24, 0.01 | +0.1464 | −0.0185 | −0.0031 | 18/20 |
| UCI digits, 0.01 | −0.0280 | −0.0007 | +0.0013 | 0/20 |

## Exact controls

### Matching the entire momentum trajectory

For the decay conventions above, fix a constant step $\eta$, SGDW coefficient $\lambda_D$, momentum $\mu$ and $q=1-\eta\lambda_D>0$. Take any common sequence of minibatches. With $v_{t+1}=\mu v_t+g_t$ and $\theta_{t+1}=q\theta_t-\eta v_{t+1}$, define $u_t=(v_t+\lambda_D\theta_t)/q$. Then

$$
u_{t+1}=v_{t+1}+\lambda_D\theta_t
=\mu q u_t+g_t+(1-\mu)\lambda_D\theta_t,\qquad
\theta_{t+1}=\theta_t-\eta u_{t+1}.
$$

These are exactly coupled heavy-ball updates with momentum $\mu q$, L2 coefficient $(1-\mu)\lambda_D$ and initial velocity $u_0=\lambda_D\theta_0/q$ when $v_0=0$. Induction gives identical parameters for every step, so any geometry statistic computed on them also agrees. This is an algebraic comparison of the two conventions in this project. See [Loshchilov & Hutter, §2](https://arxiv.org/pdf/1711.05101) for background on separating decay from the gradient.

In particular SD10 at step 0.01 corresponds to coupled L2 0.001 with momentum 0.89991 and the transformed initial buffer. The original SC experiment uses 0.9 and zero buffer, accounting for a small difference. Across 60 independent replays of SD10 (20 seeds at three rates), [the transformed updates](tables/momentum.csv) agreed to a maximum absolute difference of $6.83\times10^{-14}$ over all parameters and updates. This identity assumes constant coefficients and the specified undampened heavy-ball update. It does not justify rescaling AdamW to emulate coupled Adam.

### Row-sum dynamics and projection

For momentum SGD let $s_t=\mathbf1^\top W_t$. Every softmax data gradient sums to zero across classes. With decoupled decay and zero initial velocity, $s_t=(1-\eta\lambda)^t s_0$. Coupled decay instead gives
$s_{t+1}=(1+\mu-\eta\lambda)s_t-\mu s_{t-1}$ with $s_1=(1-\eta\lambda)s_0$. The root near one is $1-\eta\lambda/(1-\mu)+O((\eta\lambda)^2)$ at fixed $\mu$. This motivates the tenfold SGDW check for $\mu=0.9$. It is an approximation to decay on this coordinate, with no guarantee that all features will match. The audit verifies both exact recurrences.

For AdamW, changing $W$ to $CW$ adds a common scalar to each example's logits. The probability residual $p-e_y$ sums to zero, so both the classifier gradient and the upstream feature gradient are unchanged. With the same optimizer states and minibatches this argument iterates because decoupled shrinkage preserves a common shift. After centering at initialization and after every update without changing buffers, the maximum absolute centered-logit discrepancy across primary seeds at 100-update checkpoints was $2.63\times10^{-13}$. This projection changes raw self-duality and NC0 at fixed predictions and features. The argument does not apply to coupled Adam, where the parameters enter the adaptive buffers.

## Gated runs

See [the proof](proof.md) for the model, equilibrium and stability criterion. Four classes, 16 amplitudes per class and a freely trained 4 by 4 readout give 80 active parameters. Use seeds 400–407, independent Gaussian perturbations of SD 0.15 in every parameter about the AdamW equilibrium, zero buffers and full batches. Both primary gated optimizers use the same perturbed points. AdamW uses step 0.01, decay 0.6 and the dense Adam betas and epsilon. The comparison uses momentum 0.9, step 0.1 and coupled decay 0.000827495388 to match the limiting cross-entropy. An exploratory second AdamW run uses decay 0.001 and perturbs its own equilibrium. Negative target residuals in that very small-loss check use the sum of wrong probabilities to avoid cancellation. These are checks on local attraction, not a race between optimizer speeds.
