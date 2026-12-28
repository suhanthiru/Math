# Gate changes after fitting the training set

Across 92 paired starts and data settings, both full-batch methods fit a structured three-class ReLU task. During the last 16,384 updates, 676 of 1,722 retained class-1 AdamW units activated on a particular example from another class. Each visit lasted one update. The 179,404 visits were concentrated in 36 runs. Momentum SGD had none among its retained class-1 units.

The networks had widths 24, 48 and 96. AdamW used epsilon 0.5 and 1.2 million warm-up updates. Momentum SGD used 60,000 warm-up updates. We counted class-1 units with joint weight norm above 1e-8 at the start of the observation window. For count r and width m, the proposed rule predicts visits when the input tilt parameter q times sqrt(r/m) is below one.

**Limitation.** The simpler rule q at most one also classified every observed case. The grid cannot distinguish these explanations. Reused seeds and neurons within a run are dependent. The window cannot establish perpetual switching or settle neural collapse.

Run `python -B audit.py` with assertions enabled to recount the per-unit records and compare run identifiers with the prediction and replay logs. This checks recorded observations only. It does not retrain the models.
