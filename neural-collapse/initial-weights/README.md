# Can the initial weights predict which feature survives?

A controlled test perturbed every weight of a five-unit ReLU network with Gaussian noise of standard deviation 0.0003 times the scale α. We reused 64 seeds across two orientations and three scales. The 384 AdamW runs are paired observations. A feature survived if the joint norm of the first unit's incoming and outgoing weights exceeded 0.1 at the end. All remaining norms fell below 0.001.

| Decision threshold | Nominal offset | Offset from the starting weights |
| --- | ---: | ---: |
| Limiting formula | 178/384 | 238/384 |
| Numerical threshold for each scale and orientation | 298/384 | 384/384 |

The limiting formula with the nominal offset always predicted survival. It matched the 178 runs that retained the unit. Including both the numerical threshold and the initial perturbation distinguished all 206 losses as well. That accuracy is specific to this controlled test. It does not establish a universal rule for random training or full neural collapse.

Run `python -B audit.py` to recompute the outcomes and predictions from [initial and final weights](weights.csv) and [supplied thresholds](thresholds.csv). Each weight array has 17 rows and five columns in row order. The first 14 rows are input weights. For the first unit, project the input weights onto the first axis in orientation A or the normalized sum of the first nine axes in B. Add the projection of its output weights onto (2, −1, −1)/√6 and divide by α. Predict survival above the chosen threshold. Both ends of each numerical bracket give the same decisions. This audit checks the recorded weights and threshold comparisons without rerunning training or estimating the thresholds again.
