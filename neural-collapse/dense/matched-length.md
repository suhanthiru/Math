# One shorter input, the same predictions, a much smaller margin

In two matched training runs, a network classified all six examples correctly at every update from 4 through 40,000. Yet shortening the sixth input by 4% nearly erased its margin, the correct class score minus the largest competing score.

| Update | Sixth input at length 1 | Sixth input at length 0.96 |
|---:|---:|---:|
| 4 | 0.02966 | 0.02027 |
| 1,000 | 0.08049 | 0.03397 |
| 10,000 | 0.05946 | 0.00005997 |
| 40,000 | 0.05942 | 1.84 × 10⁻¹³ |

The smallest margin among the five unchanged examples was about 0.05942 at the last update in both runs. Accuracy alone hides this difference.

## What stayed fixed

Each of three classes has two examples in five dimensions. Before rescaling, same-class pairs have inner product −0.6 and different-class pairs have inner product −0.1. Both runs use the same 48-unit ReLU network with no biases, the same initial weights (seed 858000), and full-batch gradient descent on mean cross-entropy. The step is 0.12 and the coupled weight penalty coefficient is $0.98\sqrt{2/3}/6$.

Run [matched-length.py](matched-length.py) with Python and NumPy. The columns give input length, update, last update with a nonpositive margin, minimum margin on the first five inputs, and the sixth margin. This float64 replay checks one selected initialization over a finite training window. It cannot establish the limiting margin, the frequency of the effect, or a general neural collapse theorem.
