# Incidences of edges and monochromatic fours at order 45

[Three-page note](../../output/pdf/incidence.pdf) · [LaTeX](../../incidence.tex) · [Integer weights](coefficients.txt)

Suppose that a clean order-45 colouring has every own-colour codegree equal to ten. In this case some edge belongs to at most 17 monochromatic fours. The proof uses small integer inequalities, two incidence counts, and the fact that 990 is not divisible by four. **This part is independent of the large search in the companion note.** The lower bound of 15 is an identity in that [note](../../output/pdf/conference.pdf).

The estimates of at most 3,037 monochromatic fours and at most 2,282 triangles with four extensions also use the restrictions in the companion note. Its full replay is separate, in `conference-replay.zip`. These results do not exclude the conference case.

## Replay

From `glue45/regular/incidence` use a recent stable Rust and Python 3.10 or later. The checks use only their standard libraries.

```sh
rustc --edition=2021 -O -C overflow-checks=yes verify.rs -o verify
./verify
python3 -B recheck.py
python3 -B challenge.py ./verify
```

In PowerShell use `verify.exe` after `-o`, `.\verify.exe` for the program and `python` in place of `python3`. Check for a zero exit code from each step, the two VERIFIED lines and confirmation that all five mutations were rejected. See the [Rust](integer.log), [Python](recheck.log) and [mutation](challenge.log) logs.

The Rust verifier reconstructs 313 ten-vertex graphs up to isomorphism and tests 30,470 labelled combinations on the four-set side. It reads the three rows of the certificate in the order of the note, followed by the coefficients of the number of edges and the number of degree-four vertices and the right-hand side. Its only included source is [graph.rs](../multiple/graph.rs).

Python uses a separate generation order and hardcodes the coefficients. It allows repeated labellings of the ten-vertex graphs, and groups the opposite graphs by their three incidence counts. The counts in its log therefore have different units. A row of the certificate is checked by exact arithmetic in both languages.

For the original archive, compare `sha256sum -c SHA256SUMS` from the extracted root. The read-only checks need no network access or external graph data. To regenerate the small archive from this directory use `python3 -B bundle.py`. It includes only the two notes, the replay sources, the coefficient file and supporting logs and instructions.
