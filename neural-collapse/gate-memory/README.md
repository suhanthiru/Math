# When a gate reopens after the network fits

A width-three ReLU network trained on six unit inputs from two deliberately chosen starting conditions. One placed a gate just across its activation threshold (pulse). The other kept it on the inactive side (private). Both optimizers started with empty buffers. All 48 runs began with training errors and classified every example correctly throughout the measured window.

After 100,000 updates, the next 81,920 updates showed regular returns to the extra gate in all 12 AdamW pulse runs. The spacing within each run was constant, ranging across runs from 2,606 to 4,364 updates. The 12 other AdamW runs and all 24 momentum SGD runs had no visits. The starts were constructed to probe the threshold. These observations cannot tell us how often switching occurs with random starts or whether it continues forever.

Run `python -B audit.py` to recompute the gaps from the recorded activation times in `memory_main.csv`. This checks the finite records without repeating training. The CSV includes initial and final states, optimizer parameters and measured margins.
