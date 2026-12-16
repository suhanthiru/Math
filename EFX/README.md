# Four additive agents and complete EFX₀

Research draft, 16 December 2026. [Five-page note](output/pdf/four_agents.pdf) · [LaTeX](four_agents.tex) · [Lean](Lifting.lean)

**Scope.** The general four-agent existence problem remains unresolved here. All positive results use nonnegative real additive values and test the removal of every physical good, including those valued at zero. No peer review or priority is claimed. The research, code and text were developed with AI assistance.

| Result | Coverage | Evidence |
| --- | --- | --- |
| At most three good types through 20 goods | All multiplicities, ties and zero rows | 236 unconditional trees for totals 4–20. The two exact checkers agree on 6,009,596 leaves and 130,976,058 type-removal tests. Smaller totals are immediate. |
| At most three types, no limit on total | Each type with at least six copies is worth at least one third of each agent’s row maximum to that agent | 78 restricted trees, 29,849 leaves, 796,470 tests and two lifting lemmas. The constants are sharp for this uniform extension argument. |
| Ten arbitrary goods | Weak top pairs (x,a), (x,b), (c,d), (e,f) with seven distinct labels | 170 complete allocations. Independent Z3 and cvc5 builds report UNSAT for simultaneous failure. Covers 6,720 of 64,344 canonical names with a repeated top. |
| Ten arbitrary goods, another sufficient condition | A fixed greedy picking order with a sharp rank test for that order | [Proof and all 374,400 observer orders](search/greedy.md). |
| Broad ten-good counterexample search | 328 distinct positive profiles up to scaling, 840 rejected allocations | [Traces, reductions and stopping rules](search/README.md). No survivor. One run reached its budget, another returned unknown at a time limit. |

## Verify from the project root

The commands use `python` for a Python 3.12 interpreter, tested with CPython 3.12.14. In the original Windows folder use `.venv\Scripts\python.exe` in place of `python`. The certificate replays use the standard library. Keep assertions enabled when using the upstream checkers. The largest trees need substantial memory when parsed, so use one worker on a smaller machine.

```text
python independent/test_replay.py -v
python replay_atashbar.py
python extension.py check
python test_allocations.py
python independent/replay.py --total 16 --jobs 2 certs16
python verify_all.py --jobs 2
```

The last command checks every unrestricted triple from 4 to 20, including all smaller baselines. It independently enumerates the sorted triples, parses the actual headers, runs the primal cross-product and dual determinant checks, compares counts, and compares the SHA-256 digests of the decompressed JSON to [manifest.tsv](manifest.tsv). The finite proof is self-contained. [Full verification log](logs/verify_all.log) · [Extension log and hashes](logs/extended_check.log) · [Mutation tests](logs/controls.log) · [Physical expansions](logs/stress.log).

The 16–20 portion alone has 135 trees, 5,378,692 leaves and 117,864,339 tests. As an additional check, Atashbar's unmodified checker 2 accepted all 135, with 64 random rational profiles per tree. To repeat this for any single total use `python sweep.py dual 16 --jobs 2 --samples 64`. Logs are in `logs/dual16.log` through `logs/dual20.log`. The command `python sweep.py primal 16` optionally invokes his first checker, which is slower.

### What is checked

Each unconditional tree is a gzip-compressed JSON object with fields `n`, `m` and `tree`. A split `["S",i,d,left,right]` selects nonnegative and nonpositive signs of row i dotted with d. Both children include the boundary. A leaf `["L",X]` is a four-by-three matrix of counts. Certification checks completeness and all types removable from each target throughout its whole region. Testing one copy covers every physical copy of that type. See [checker documentation](independent/README.md).

**The trees under `extension/` have different semantics.** Use `extension.py check` for these files. The file prefix r3_h6 means that for each base type t with count at least 6, the root requires 3v(t) ≥ v(u) for every u in each row, and each target must pass the t-removal inequality even if it contains no t. The two programs [extend_primal.py](independent/extend_primal.py) and [extension_dual.py](extension_dual.py) reconstruct these extra requirements. The latter uses determinant routines from Atashbar. The counts 6 through 9 are residue representatives modulo 4. The proof on page 3 explains how matched favorites reduce instances to the small-type branch and how to undo the reduction.

## Find an allocation

```python
from allocate_types import allocate
from baseline import is_efx0, margins, paired_allocation

print(allocate([1000, 10, 2], [[2,1,3], [1,2,0], [3,1,2], [0,0,0]]))
# [[250, 2, 1], [250, 3, 0], [250, 3, 0], [250, 2, 1]]
```

`allocate` accepts one to three counts and four rows of exact per-copy values. It returns four rows of counts and checks its answer against the original instance. It raises a ValueError if it cannot certify the residual region. `margins` and `is_efx0` take values for individually labeled goods and a list of four bundles of zero-based indices. Use integers, Fractions or exact decimal/rational strings. Floating-point inputs are rejected. [Paired lookup example and named nine-good replay](baseline/README.md).

## Ten arbitrary goods and baseline

Install the pinned solvers into a local environment for the SMT commands. The saved traces and the independent physical enumeration need no solvers.

```text
python -m pip install -r requirements.txt
python -X utf8 baseline.py
python baseline/paired_cover.py
python search/greedy.py
python ten_search.py --replay search/ten.jsonl
python ten_search.py --replay search/single.jsonl
python ten_oracle_test.py
```

The paired menu is checked from scratch using an exact real system with weak ranks and no normalization. Rejection of all candidates at once is infeasible. The two backend verdicts are trusted for this result. The 57,624 other repeated-top names are outside this particular coverage count. No volume or probability interpretation is intended.

We reconstructed the nine-good subregion b=(0,7,8), s=(6,5,4), t₁=1 with a fresh two-allocation cover. The full Alkassar–Fouz–Mehlhorn archive was not replayed. Exhaustive enumeration at each of their two Section 7 profiles reproduced the counts 1,680 and 5,544. For the three-type baseline, the original (4,3,3) tree matched its archived hash and passed both original checkers. It has 13,480 leaves. Our newly generated tree for that triple has 861.

## Regenerate and compile

Rust 1.97.0 was used with no third-party crates. The Rust program finds trees. Its search heuristics and machine arithmetic do not enter the independent verification. After building, replace 16 in the second command by each total from 4 through 20. Generation refuses to overwrite a different decompressed tree. The commands work from the project root. Use the native executable extension on Windows.

```text
rustc --edition 2021 -O -C overflow-checks=yes generate.rs
python sweep.py generate 16 --jobs 2
python extension.py generate
lean Lifting.lean
pdflatex -no-shell-escape four_agents.tex
pdflatex -no-shell-escape four_agents.tex
```

The Lean 4.8.0 file uses core only. It proves the two lifting statements about EFX inequalities in an abstract ordered additive domain, with the required laws made explicit. Physical partition bookkeeping and certificate replay are outside Lean. The [compiler output](logs/lean.txt) reports only propositional extensionality. The PDF in this folder was built with MiKTeX and visually reviewed.

## Prior work and attribution

* [Alkassar, Fouz and Mehlhorn, 2608.08590v1](https://arxiv.org/html/2608.08590v1) give the reference nine-good proof, region language and Section 7 profiles.
* [Tohid Atashbar, Hexagon 2612.00537v1](https://hexagonmath.org/2612.00537v1) proves the three-type result through 15 goods. The [original repository](https://github.com/tatashbar/efx-three-types-of-goods/tree/main/verification) supplies the two unmodified Python checkers, one original certificate and the manifest in `atashbar/`. Paths have been flattened. The original checkers are MIT licensed. The manifest and certificate are [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [Atashbar's license](atashbar/LICENSE). All `certs*/` and `extension/` trees were generated afresh.
* [Xuyang Peng, Hexagon 2612.00534v1](https://hexagonmath.org/2612.00534v1) studies sufficient abundance for fixed profiles and the structure of feasible inventories. The new bounded-ratio statement here restricts the profile at the given counts.

The literature check on 16 December 2026 included the supplied papers, the repository, recent indexed arXiv and Hexagon results and related problem trackers. I found no general additive resolution or matching three-type extension there. This cannot rule out unpublished or unindexed work.
