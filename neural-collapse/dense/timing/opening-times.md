# How long can a ReLU stay inactive?

In one width-64 network, changing a tiny positive inner product between examples in the same class delayed some activations by tens of thousands of updates. The starting weights were selected after a discrepancy between two numerical implementations. This example gives no estimate of how common the effect is.

There are three classes with five unit inputs each. The inner product of different examples is δ within a class and −0.04 across classes. The network has a ReLU hidden layer, no biases and three output scores. Full-batch momentum SGD uses mean cross-entropy, step size 0.008, momentum 0.9 and coupled weight decay 0.07 on both layers.

At step 1,731 the same 105 tracked neuron and example pairs were inactive in both runs. The table gives the first and last times among those pairs to become positive after that step. Times count updates from initialization.

| Within-class δ | First opening | Last opening |
|---|---:|---:|
| 10⁻¹⁴ | 4,716 | 9,025 |
| 10⁻¹²⁰ | 45,870 | 72,678 |

At step 10,000 all 105 pairs had opened in the first run and none had opened in the second. This illustrates how the stopping time can change the apparent pattern of active features. Activation counts alone cannot establish neural collapse.

## Replay

Run `python -B replay.py` with NumPy and assertions enabled. The script reads the starting weights in hexadecimal and compares all 210 opening times against the two endpoint runs in the accompanying data. The other positive settings are included for comparison.

The update uses the specified inner products directly in preactivation coordinates. A floating-point dot product of the input vectors can lose the tiny within-class term to rounding. This is a finite numerical replay. It does not establish the long-time limit.
