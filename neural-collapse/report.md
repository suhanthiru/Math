# Which features collapse after the last training error?

*Research note · 27 December 2026 · draft for independent verification*

**Two scatter measures ranked the same runs differently.** At 4,000 updates on balanced Gaussian data, AdamW had higher total relative within-class scatter but lower conventional NC1 than momentum SGD with coupled L2. This happened in all 20 initial pairs and 75 of 80 fresh pairs. At equal cross-entropy 0.01 the same combination appeared in only 1 of 20 and 9 of 80 pairs. A separate local proof shows why a nonzero classifier row sum alone cannot rule out feature collapse.

## Question and reproduction

[Hong & Ling](https://www.jmlr.org/beta/papers/v27/24-1429.html) study geometry at regularized minimizers. [Zhao et al., Proposition 2.1 and §4.4](https://arxiv.org/pdf/2602.16642) analyze a necessary condition for the combination of simplex geometry and classifier self-duality. Their adaptive theory uses a sign update and leaves the broader dynamics of the feature metrics open. We asked [before training](plan.md) whether two-moment AdamW can attract unequal features to zero within-class scatter and a centered simplex while the classifier row sum stays nonzero.

The empirical baseline is a small conceptual reproduction. For each seed, four Gaussian classes contribute 16 samples each in 96 dimensions. A bias-free network has 64 ReLU units and a linear softmax readout. All comparisons pair the data, initialization and batch order. The main step is 0.01, nominal decay 0.001 and batch size 16. SGD uses momentum 0.9. Adam uses betas 0.9 and 0.999, epsilon $10^{-8}$ and bias correction. We compare L2 inside the optimizer with multiplicative decay outside it. [Methods and data](methods.md) detail the differences from the published experiments.

## Empirical evidence

Median training results over seeds 0–19 at update 4,000 follow. All runs in this table stayed at zero error after first reaching it. CE excludes penalties. $R$ divides the within-class covariance trace by the between-class trace. Conventional NC1 uses the pseudoinverse of between-class covariance. $D$ measures the distance of the normalized centered class Gram matrix to a simplex. Lower values indicate closer agreement with each property.

| Optimizer | First zero, update | CE | $R$ | NC1 | $D$ |
|---|---:|---:|---:|---:|---:|
| Momentum SGD + L2 | 62.5 | 0.003775 | 0.814 | 0.0357 | 0.0945 |
| Momentum SGDW | 62.5 | 0.000940 | 1.178 | 0.0467 | 0.1042 |
| Adam + L2 | 11 | 0.002970 | 0.0276 | 0.0129 | 0.0625 |
| AdamW | 11 | 0.00000364 | 1.013 | 0.0270 | 0.1046 |

**What NC1 misses.** The four centered means span only three of 64 feature dimensions. NC1 ignores all variation orthogonal to that span. At update 4,000 the median fraction of within-class scatter outside it was 96.4% for AdamW and 94.5% for coupled SGD. In all 20 pairs AdamW had less scatter inside the span relative to between-class variance, and more outside. Even the falling $R$ for AdamW concealed a rise in absolute within-class trace from 6.46 at first zero to 20.26. The between-class trace grew faster, from 1.99 to 20.05. [Decomposition](tables/decomposition.csv) · [Trajectories](figures/trajectories.png)

![Paired differences in R and NC1 at fixed time and at equal loss. Most points leave the highlighted quadrant when loss is matched.](figures/validation.png)

At equal loss the reverse ordering (lower total scatter ratio but higher NC1 for AdamW) appeared in 10 of 20 initial and 29 of 80 fresh pairs. A [second loss-matching method](tables/crosscheck_summary.csv) recomputed the features at weights yielding CE 0.01 and gave the same counts. At steps 0.003 and 0.03, only 1 of 20 and 0 of 20 initial pairs, respectively, showed the highlighted ordering at update 4,000.

**Training progress.** For the [80 fresh pairs](tables/fresh.csv), the median paired difference in $R$ (AdamW minus coupled SGD) was +0.211 at 4,000 updates and −0.012 at CE 0.01. Pointwise order-statistic intervals were [0.186, 0.223] and [−0.035, 0.006]. All pairs crossed 0.01. The simplex comparison was more variable. AdamW had lower $D$ in 10 of 20 initial and 51 of 80 fresh pairs at update 4,000. Extending the initial runs to 40,000 updates gave median $D$ of 0.0974 for AdamW and 0.0711 for coupled SGD. These finite-time rankings depend on the checkpoint.

**Decay and speed.** In the initial runs, switching SGD to decoupled decay reversed the $R$ comparison with AdamW in 19 of 20 pairs. Raising SGDW decay tenfold nearly recovered coupled SGD's median $R$ (0.8135 versus 0.8142), consistent with momentum amplifying coupled decay. Adjusting momentum and the starting buffer as well gives [exactly the same parameter trajectory](methods.md#matching-the-entire-momentum-trajectory) for the corresponding coupled and decoupled SGD updates. For Adam, coupling produced smaller $R$ than AdamW in all 20 initial and 80 fresh pairs. On [UCI digits](data/README.md) the Adam coupling effect persisted, but AdamW had lower $R$ than coupled SGD in 19 of 20 pairs.

In an exploratory control both decoupled optimizers restarted from identical zero-error weights with fresh buffers and the same per-update shrinkage. Calibrating the AdamW step on five separate seeds gave median CE 0.00889 versus 0.00941 for SGDW after 500 updates. AdamW had lower $R$ and NC1 in all 20 pairs, and lower $D$ in 16. This comparison controls direct decay and approximately matches progress. It cannot identify a universal optimizer ranking. [Paired comparisons](figures/controls.png) · [All settings](tables/medians.csv)

## Proof in a reduced model

**Yes, locally.** Give each example its own positive trainable amplitude on a class-specific coordinate and train the entire readout. For the [explicit parameter range and step-size bound](proof.md), full-batch AdamW with zero initial moments attracts an open set of strictly correctly classified, noncollapsed starts to equal amplitudes. The centered means become an exact simplex. The readout has one positive entry $p$ and $K-1$ equal negative entries $-b$ per column, with $p-(K-1)b<0$. Thus the raw readout fails self-duality even though the features collapse. The proof establishes attraction through the discrete linearization and bias corrections. Stationarity alone would be insufficient, as [Su, Chen & Liu](https://arxiv.org/abs/2611.11526) emphasize.

For eight perturbed starts, the largest AdamW parameter discrepancy from the prediction was $1.19\times10^{-6}$ at 120,000 steps with decay 0.6. The row-sum norm approached 6.667. A coupled SGD control with the same limiting loss approached zero row sum. At decay 0.001, a separate two-million-step AdamW check reached the predicted 0.08246 row-sum norm within $10^{-8}$. [Gated dynamics](figures/gated.png) · [Numerical checks](logs/gated)

The construction supplies the correct gates at initialization. Whether a dense network learns comparable structure from generic initial weights remains open here. The proof concerns feature collapse and the raw readout separately. It makes no claim of full neural collapse, generalization, or priority.

[Reproduce and audit](README.md) · [Proof](proof.md) · [Methods](methods.md) · [Validation plan](validation_plan.md)
