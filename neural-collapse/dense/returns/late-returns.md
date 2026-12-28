# A tiny neuron can recover a million updates later

At update 800,000, the joint weight norm of neuron 220 in run 12811 was about 6 × 10⁻⁵³. It passed 10⁻⁷ at update 1,934,307 and 0.15 at update 2,116,465. Judging this neuron by its size at the first checkpoint would have missed the recovery.

We tracked three small neurons selected for their predicted growth and one larger comparison neuron. The width-1,024 ReLU networks had three classes of five examples each, with orthogonal inputs within each class. AdamW used a step size of 0.02, weight decay 0.28, epsilon 0.25 and moment rates 0.9 and 0.999. The projection update used the specified input inner products directly.

Each entry gives the first recorded update at or after 800,000 above the threshold. A dash means the norm was already above it. Column indices start at zero.

| Seed, column | Initial log₂ norm | $10^{-7}$ | .001 | .02 | .05 | .10 | .15 |
|---|---:|---:|---:|---:|---:|---:|---:|
| [12811, 220](lateobs_12811_events.csv) | −173.445 | 1,934,307 | 2,034,724 | 2,068,651 | 2,081,066 | 2,094,688 | 2,116,465 |
| [12812, 347](lateobs_12812_events.csv) | −32.979 | 873,451 | 973,869 | 1,007,795 | 1,020,210 | 1,033,832 | 1,055,610 |
| [12812, 564](lateobs_12812_events.csv) | −89.706 | 1,302,729 | 1,403,461 | 1,437,498 | 1,449,962 | 1,463,665 | 1,485,901 |
| [12814, 163](lateobs_12814_events.csv) | −8.715 | — | — | 823,495 | 835,366 | 848,111 | 865,851 |

![Measured trajectories and threshold prediction errors](late_return.png)

## What the forecasts captured

An exponential forecast multiplied the initial norm by a fixed growth factor at every step. At 0.02 it predicted the crossings 1,035 to 2,628 updates early. A quadratic correction reduced those errors to five or six updates, but missed the 0.15 threshold by up to 5,178 updates.

A reduced simulation replaced the mature neurons with identical copies and omitted weak, partially active neurons. It matched all 22 later crossings to the recorded step. The first two thresholds and coarse snapshots were available before refinement, so these comparisons include retrospective checks.

Run `python -B check_returns.py` to recompute the exponential forecast and compare the saved predictions with the recorded threshold brackets. This checks the logs only. The selected examples do not estimate how frequently late returns occur or establish a general neural collapse limit.
