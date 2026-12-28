# When one partition cannot supply all three choices

Set aside a fixed pair of goods J. Can we divide everything else into three bundles once, then let a fourth person take any one of those bundles? The three remaining people must be able to divide J and the two remaining bundles among themselves so that each values their own share at least as much as any other share after any one item is removed. This includes the share already taken.

The answer can be no, with either nine or ten goods outside J. A different division or splitting J can still work. The [original review archive](EFX-prescribed-choice.zip) includes the file checksums.

These two examples disprove an auxiliary statement about three additive rows with a prescribed set $J$. They leave the four-agent EFX₀ problem open. The second example even has a four-slot solution for any monotone fourth chooser after $J$ is split.

Read the [singleton proof](notes/exchange/nine/singleton_choice.md), [pair construction](research/ten_no_partition.md) and [hand proof for the pair](notes/exchange/nine/ten_hand.md). The two exact checks for the pair use different data representations and enumerations. Both examples use strictly positive integer prices with distinct subset sums. The final check allows each omission to use a different recipient of $J$ and measures how many goods must switch sides between the other two parts.

All four checks require only the Python standard library. Run from the extracted directory.

~~~text
python -I -S -B notes/exchange/nine/singleton_choice.py
python -I -S -B research/ten_no_partition.py
python -I -S -B research/ten_no_partition_audit.py
python -I -S -B research/three_distances.py
~~~

The archive contains the counterexamples and their proofs. References to earlier positive results in the larger project are given as paths. Those results are used only to identify how far the guarantees extend. They are unnecessary to verify the two obstructions.
