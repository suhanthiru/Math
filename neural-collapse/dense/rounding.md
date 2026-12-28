# Two apparent training successes caused by rounding

A binary64 run gave positive final training margins on 91 of 512 fixed starts. Two of these successes are impossible in real arithmetic. The two real-arithmetic classification tables agree on 89 fits and 423 starts that lose a class. The independent calculation below checks the two disagreements and the table counts. It does not reclassify the other 510 trajectories.

## Experiment

The network is a width-three ReLU layer followed by a three-class linear readout, without biases. For each class k from 0 to 2 the two inputs are $e_{3k}+e_{3k+j}$ for j equal to 1 or 2, using zero-based coordinates. The first 27 weights form a 9 by 3 matrix and the last nine form the 3 by 3 readout, both in row order. The full-batch update multiplies all weights by 9/20 and subtracts 11/4 times the gradient of mean softmax cross-entropy evaluated before the update. Momentum is zero.

## Why the class cannot return

| Start | Class | Upper bound on the largest of six preactivations after step one |
|---|---|---:|
| 31105 | 1 | −0.02368 |
| 31193 | 2 | −0.00691 |

After that step all three hidden units are off for both examples of the class. Their loss gradients through the ReLU vanish. No other class uses these three input coordinates. Every later step therefore multiplies their input weights by 9/20, preserving the negative signs. Both examples have zero logits forever and cannot have a positive margin.

The [floating-point trace](logs/hb_underflow.csv) shows the preactivations reaching the smallest subnormal scale. Rounding individual weights can break the cancellation that keeps the sum negative. Both runs later show positive margins. These selected starts do not estimate a population success rate.

## Check

Run [audit-dead.py](audit-dead.py) from this directory with Python and python-flint, assertions enabled. It uses 180-bit interval arithmetic on the [dyadic starts](logs/hb_cohort_starts.csv) and compares the [first](logs/hb_cohort_plain.csv) and [second](logs/hb_cohort_plain_second.csv) tables. The label private denotes a fit with one distinct active unit per class in the limiting model.
