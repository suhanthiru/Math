# Nearly identical predictions can hide different features

Two deliberately calibrated six-example tasks compare AdamW and momentum SGD. Within each pair the optimizers started with identical inputs and weights. Both classified every training example correctly at the end. Their predicted probabilities differed by less than 0.0000051 in every entry. Yet examples of the same class could be much closer together in one network's hidden layer.

| Task | Paired starts | AdamW scatter | Momentum SGD scatter |
| --- | ---: | ---: | ---: |
| 10 hidden units | 16 | 0.000375 | 1.5 |
| 59 hidden units | 8 | 1.499828 | 0 |

Scatter divides the sum of squared distances to each example's class mean by twice the sum of squared distances of the three class means to their overall mean. Zero means each pair of classmates has identical hidden features. The ordering reversed across tasks in every tested pair. The data and initialization changed along with width, so this comparison cannot isolate a width effect or rank the optimizers in general.

## Scope and replay

These are the tuned inputs at nominal step 0.004 and normalized time 12,000. Momentum SGD used momentum 0.9 and normalized step 0.04. AdamW used moment rates 0.9 and 0.999 with epsilon 1. Both used nominal decay 0.09. Gaussian perturbations of the initial weights had standard deviations 0.00001 and 0.00000001 respectively for the two tasks. The comparison excludes perturbed inputs and larger initial noise.

Run `python -B audit.py` with NumPy. The script reads [paired input and weight records](pairs.csv), checks the starts, and recomputes the hidden activations, class probabilities and scatter directly from the saved final weights. It does not repeat training or establish a limit at infinite time.
