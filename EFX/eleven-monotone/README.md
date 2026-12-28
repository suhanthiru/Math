# Four people and up to eleven goods

[Download the proof and checks](EFX-eleven-goods.zip) · [SHA-256](EFX-eleven-goods.zip.sha256)

This computer-assisted draft extends the [ten-good argument](../ten-monotone/) to eleven goods. Three people add up nonnegative item values. The fourth can value combinations in any way that never makes a bundle worse when an item is added. The goal is to assign everything so that removing any single item from someone else's share eliminates envy, even when the observer values that item at zero.

The draft rules out the remaining ways that reserving a bundle for the fourth person could force goods to go unassigned. The last five cases have two certificate checks. At twelve goods, reserving a pair can leave ten goods outside it, beyond the argument here.

Extract the archive and start with `research/eleven.md` and `notes/literature/eleven_audit.md`. From the extracted folder run `python -B -I -S replay.py --jobs 2` with Python 3.12. The 253-file manifest and all 19 checks passed in a fresh extraction. The checks cover finite deductions and controls. The written reductions and cited theorems still require mathematical review. The general four-person question remains open.
