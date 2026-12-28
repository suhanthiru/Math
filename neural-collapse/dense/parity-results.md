# Perfect training accuracy with different activation patterns

All 288 controlled runs classified every training example correctly from the first update onward. Yet at the largest learning rate every final ReLU activation pattern differed from its target. This is a finite training experiment on structured data with a deliberately patterned readout. It does not estimate how often this happens under unrestricted random initialization.

Each class has two inputs, each the sum of a shared class coordinate vector and a private sample coordinate vector. The two-layer network starts with all hidden units active. Its noisy classifier weights encode a balanced pattern of positive and negative entries, with a bias in the initial weights toward label zero. The target gates activate each unit on the classes assigned positive entries. Both layers train without fixed gates.

We used full-batch AdamW with decay 2 and moment coefficients 0.9 and 0.999. Each learning rate covers 4, 6, 8 and 12 classes, width twice the class count minus two, three epsilon values (0.001, 0.00001 and 0.00000001) and the same eight seeds per class count (4100 through 4107). Training stops at the first update where step count times learning rate reaches 50.

| Learning rate | Updates | Exact final gate match | Maximum parameter error at most 0.00001 |
|---|---:|---:|---:|
| 0.0005 | 100000 | 96/96 | 80/96 |
| 0.0015 | 33334 | 96/96 | 0/96 |
| 0.003 | 16667 | 0/96 | 0/96 |

Parameter error measures distance to the constructed stationary target. Missing that tolerance at the stopping time does not establish divergence or rule out other collapse geometries.

## Reproduction

With NumPy installed, run the following in a fresh copy of this directory. The script rewrites [the trajectory log](logs/parity.csv).

    python -B parity.py main

Select rows where t equals steps. Count mismatched equal to zero and param_error at most 0.00001 by eta. A last_bad value of zero means the last error occurred before training. The coordinator recounted all 288 endpoints and replayed 4,664 saved records covering the first 200 steps of every run and all saved steps for eight runs with four classes, epsilon 0.00001 and learning rate 0.003.
