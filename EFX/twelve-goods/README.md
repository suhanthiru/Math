# Dividing up to twelve goods among four people

**Proof draft awaiting independent review.** Each person assigns nonnegative values to individual goods and adds them to value a bundle. The proposed allocation assigns every good. Each person values their own bundle at least as highly as anyone else's after any one good is removed from that other bundle. This includes goods the observer values at zero (EFX₀). The unrestricted problem remains open.

[Download the manuscript and verification files](EFX-twelve-goods.zip) · [SHA-256](EFX-twelve-goods.zip.sha256)

Extract the archive and open research/twelve_complete.md inside EFX-twelve-goods. From that directory, use Python 3.12 with the standard library.

- Run `python -I -S -B replay.py --new` for the three latest checks.
- Run `python -I -S -B replay.py` for all 38 checks.

The publication review matched 3,859 manifest entries and reran the latest three checks. Both engines passed 96 positions across six shapes, covering 119 traces. The checkers rejected all 113 negative controls. The review did not repeat the earlier 35 checks or independently establish the arguments by hand and the underlying literature results.
