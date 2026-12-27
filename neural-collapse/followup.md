# Follow-up checks

Decided after viewing the initial Gaussian comparisons and before running these checks. Treat all as exploratory.

1. Replace Gaussian inputs by 64 examples from the UCI optical digits training file (see data/README.md). Use exactly the same four-class, 20-seed, eight-arm comparison at step 0.01. Only the input dimension, data and preprocessing change. Estimate no test accuracy.
2. Calibrate the AdamW step on separate Gaussian seeds 100–104 after a common SGD warm start, to match median log loss of decoupled momentum SGD at update 500. Keep the per-step decay factor fixed at 0.99999, adjusting the AdamW coefficient inversely with the step. Freeze that step across seeds 0–19. Compare at 500 updates and at the CE 0.01 crossing. This is a check on speed and direct shrinkage, not an exact per-seed match. No geometry metrics enter calibration.
3. In the Gaussian AdamW runs at step 0.01 and decay 0.001, project classifier rows to zero sum at initialization and after each update, leaving buffers intact. In exact arithmetic the samples' softmax and the gradients are unchanged. Measure any discrepancy in float64, and distinguish the centered and raw alignment diagnostics.
