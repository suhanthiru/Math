# A marked edge on the torus and the genus-two gluing conjecture

**Research manuscript and reproducibility archive · 16 December 2026**

[Paper](output/pdf/Ulrigg-genus-two.pdf) · [LaTeX](manuscript/main.tex) · [54-vertex witness](results/G3.json) · [64-vertex witness](results/G64.json) · [Independent checker](src/verify.py)

## What is proved and what is open

The target is the final conjecture in §5 of [Ulrigg, version 1](https://arxiv.org/html/2612.12823v1), with every input a bridgeless cubic graph without a proper three-edge-coloring. The supplied positive controls are published genus-three examples. There is no claimed genus-two counterexample.

* The sphere with two marked contractions is excluded at every order. This step and the initial boundary reductions are due to the [Davis–Codex notes](https://github.com/1337isnot1337/solved-conjectures/tree/548d537e8b458f898851c8f320f4da75a4ed6d6d/research/grunbaum-double-torus). The paper includes proofs and indicates which results come from those notes.
* The open question is whether a simplicial once-punctured torus can have precisely the boundary words 1111 and 1212 up to renaming colors. The fixed arm has the complementary words 1122 and 1221. A single successful central input suffices.
* A central snark admitting such a marked contraction has ordinary orientable genus two. Girth at least six is excluded at every order. In a smallest failure a pentagon must avoid both ends of the mark, there is at most one square, and a cyclic cut of size four or five has a side on at most seven vertices.
* The paper gives two levels of computational lower bounds. Both use the completeness of the specified public graph lists. The extra step uses the 21 irreducible torus triangulations and one complete reverse enumeration.

| Evidence | Central vertices | Glued cubic vertices | Triangles with a separating cycle of length at most five | Primal vertices in that case |
| --- | ---: | ---: | ---: | ---: |
| Two catalogue implementations | 40 | 58 | 58 | 27 |
| With the primary reverse enumeration | 42 | 60 | 60 | 28 |

If a smallest central failure has a square, the separate octagon calculation gives at least 48 vertices. The minimum arm has 20. In the broader coloring question the last two columns apply only when there is a short cycle separating the handles. In that setting every even simplicial triangulation is colorable. A putative uncolorable one has dual oddness two and lifts to colorable double covers. The unrestricted simple genus-two question and the unbounded single-site problem remain open. The 18-triangle example with parallel edges fails the polyhedral intersection test.

## Reproduce the controls first

Use a clean extraction. The commands below assume the project root, Python 3.12 with its standard library, a 64-bit machine and binary-preserving extraction. On systems that use `python3`, substitute it for `python`. The archived environment used CPython 3.12.14, Rust 1.97.0 (edition 2021) and stock Lean 4.24.0. There are no required Python packages, Rust crates, SAT solvers, GPUs or remote services for the controls. Replays can rewrite result files. Check the manifest before a replay and keep a clean copy for comparison.

```sh
python src/bundle.py
python src/fetch.py --check
python src/verify.py
python src/replay.py quick
```

The first command applies to the extracted archive, which includes `MANIFEST.sha256`. The second hashes all small catalogue and supplement files. The third independently reconstructs rotations from consecutive triples in the published polygons, counts each directed edge, checks links, Euler genus and all face intersections, and verifies the coloring obstruction. The last command also rebuilds the gluings and small certificates, recomputes the disk and switching tests, verifies the arm maps, checks the short-return transcripts and reads the reverse-search accounts. It needs neither Rust nor Lean.

| Control | V | E | F | Orientable genus | Polyhedral |
| --- | ---: | ---: | ---: | ---: | --- |
| Contracted Blanuša center | 16 | 25 | 9 | 1 | no, the weak conditions hold |
| Subdivided and identified Sn7 | 21 | 32 | 11 | 1 | yes |
| G3 | 54 | 81 | 23 | 3 | yes |
| Second genus-three example | 64 | 96 | 28 | 3 | yes |
| G4 | 66 | 99 | 27 | 4 | yes |
| Second genus-four example | 76 | 114 | 32 | 4 | yes |
| Parallel-edge control | 18 | 27 | 7 | 2 | no, a pair shares three edges |

`results/G3.json` and `results/G64.json` contain graph6 inputs, relabelings, component maps, attachments, final edges, rotations and oriented faces. Each attachment lists four arm ends in center rotation order. The site is last in each arm. In G3 the original Blanuša marks are {3,13} and {6,16}. In each copy of Sn7 remove {0,1} and {17,19}, with attachment (17,0,19,1). Labels here are zero-based. The raw supplement is one-based and closes each facial polygon by repeating its first vertex.

The recorded positive controls have **zero** Tait colorings. In `results/*.odd.json` each matching is encoded by successive mates of the least unused vertex and is accompanied by an odd complementary cycle. The independent checker regenerates the entire matching set, removes each matched record exactly once and tests each supplied cycle. It also counts proper edge colorings by a separate dynamic program, checking six labeled colorings on K4. The negative coloring evidence is combinatorial, with no external solver verdict to trust.

## Verification levels

| Command | Scope |
| --- | --- |
| `python src/metrics.py` | Recheck all tabulated totals, recompute counts from retained masks, compare parent blocks, check the numerical LaTeX against the records. |
| `python src/torus_audit.py` | Check the pinned Rust source and the two sets of order-20 records, their index ranges, the partition arithmetic, trial counts, histograms and sums. |
| `python src/returns.py --records` | Regenerate the short-return indices and compare the two stored transcripts and the table. |
| `python src/replay.py records --deep` | Also unpack the decorated spheres and check every stored lift and coloring. This requires more time and disk than the quick test. |
| `python src/leancheck.py --regenerate` | Generate Lean constants and recheck the formalized statements. Use `--lean PATH` if needed. |

A checksum identifies a stream. It cannot prove that the originating list is complete. The paper gives the generation, reductions, coverage and pruning arguments. Rechecking individual colorings from the large torus and octagon runs requires replaying the relevant program. Only counters and signatures were saved for those bulk runs.

### Formal scope

The graphs, face tests, Euler arithmetic, two explicit genus-three joins and noncolorability of both the inputs and all four published assembled graphs are checked against concrete finite data. The abstract two-site switching theorem has stated boundary hypotheses. The files `Height.lean`, `Pentagon.lean`, `Covers.lean` and `Opening.lean` address specified local calculations and algebra. `Disk.lean` and `Wheels.lean` verify finite logical implications about masks, using `bv_decide` with compiled reduction. See the axiom lists in `results/Lean-*.log`. The other listed checks use kernel proofs with standard logical axioms. Neither the topology, external classification theorems, program correctness nor global search completeness is formalized.

## Commands for complete computational reproduction

These are instructions for independent reproduction of existing results. The expensive modes are optional when reading the saved accounts. They can take many CPU-hours. Run in separate extractions if checks will run concurrently. Temporary executables and streams are written to `work/`. For a full replay allow at least 12 GB of extra disk for compressed inputs and intermediate streams. The raw snark lists are read in blocks.

```sh
python src/replay.py controls -j 4
python src/replay.py rotations -j 4
python src/fetch.py --all
python src/replay.py catalogues -j 4
python src/replay.py spheres --deep
python src/replay.py reverse -j 4
python src/metrics.py --hash-catalogues
```

The `rotations` line is an abbreviated replay starting at the supplied masks. The `catalogues` line already includes those searches. After `fetch.py --all`, the single command `python src/replay.py full -j 4 --deep` combines the control, catalogue, reverse and sphere computations. Lean is separate. Worker counts determine concurrency only.

### Coverage and checkpoints

1. `src/rotation.rs` traces successive darts. `src/paths.rs` joins partial paths and propagates forced signs. The control mode includes the direct checks on Ulrigg's inputs, the two-site cases through order 22, arm enumeration and comparison with literal rotations. There are 2,919 initial arm pairs, eight weak successes and five also passing the opposite-face test.
2. `src/screen.rs` and `src/recheck.rs` independently filter the cyclically four-edge-connected House of Graphs lists at girth at least four through 36 and at least five at 38. The retained files `results/kept*.txt` list graph6 and a nonzero hexadecimal mask of edges in graph6 order. There are 1,484,051,649 graphs, 83,206,744,365 marks and 1,838,131 retained marks. The two search implementations find no admissible pair among them.
3. The two square expansions `src/squares.rs` and `src/square_audit.rs` fill the girth-four gap for the minimum-order obstruction by testing insertions on all parents through 36. The separate cyclic-connectivity-five file at 38 is used only for the order-40 square case under minimality. The `*.tsv` records include whole-line block hashes. After an interrupted local run, with the relevant executables already built, the following commands check a completed prefix and continue it. The first two orders are **parent** orders.
   
```sh
python src/resume.py squares 36 -j 2
python src/resume.py audit 36 -j 2
python src/resume.py solve 38 -j 2
python src/cyclic5.py both -j 2 --resume
```

4. The two decorated-sphere listings are compared as exact sets. The archive includes the 284,656 rooted decorations in `results/sphere64.txt.gz` and their matching evidence in `results/matching64.gz`. The unbounded girth-six proof uses the local calculation, independent of this finite sphere bound. To recheck the local implications with their second implementations use the following commands.

```sh
python src/collar.py --audit
python src/rim.py --audit
python src/returns.py
```

5. The reverse program enumerates unlabelled simple torus triangulations of minimum degree five. Its argument is the number of primal vertices in the completed map, half the target central order. Types A and C are tested on the final order and B on the preceding one. Here are the individual commands behind the reverse replay.

```sh
python src/triang.py 13 --threshold 10 --parts 7 -j 3
python src/triang.py 13 --name independent --threshold 11 --parts 9 -j 3
python src/tricheck.py --n 13 --no-build
python src/triang.py 20 --threshold 12 --parts 512 -j 7 --resume
python src/octagons.py 18 --resume
python src/octagons.py 18 --audit
python src/trireport.py
```

The first two programs agree on the 9,854 distinct maps at order 13 under a third canonicalization. Their map sets are compared directly. The primary order-20 computation is complete on all 512 classes of 97,236 subtrees. It checked 200,159,055 maps at order 20. There were 12,009,543,300 type-A trials, 2,211,819,385 type-B trials and 22,627,678 type-C trials. Multiplicity counts choices on each map. All were colored. The order-20 primary run also matches the published minimum-degree-five counts through order 17. The octagon count is independently recovered by inclusion-exclusion through 18 interior vertices. The coloring tests on disks use the first listing.

`--resume` on the triangulation commands reuses validated JSON blocks only from the same source, seed file, mode and split. Each canonical construction path enters a numbered subtree once, at its first size at least the specified threshold. For example, if that subtree has zero-based number `i`, its block for the main run is `i % 512`. Keep the threshold and number of blocks unchanged. A positive output or nonzero return code prevents a clean negative report. Any putative hit would still have to pass the simplicity, gluing, embedding and noncolorability checks in the paper.

**Independent run at 20 is incomplete.** The separate matching-based traversal used `python src/triang.py 20 --name independent --threshold 12 --parts 509 -j 4 --resume`. Only indices 0 through 480 were saved. The 178,997,848 maps in `results/independent20.partial.json` are reported for transparency. The two trees have different canonical reductions. No totals mix these runs. The additional negative step uses the primary traversal alone. To check two independently completed order-20 files, `python -c "import sys; sys.path.insert(0,'src'); import trireport; trireport.compare(20)"` compares counts, histograms and checksums. That comparison requires a complete second traversal.

### Sources and integrity

* The 11 small numeric files under `data/ulrigg` come from the [pinned supplement](https://github.com/austinulrigg/grunbaum-edge-coloring-conjecture/tree/c9f1485718e1a53dd5e947d3d1c725e4fdeaf012). `python src/fetch.py --supplement` compares their hashes with the remote files. The [parallel-edge case](https://itsdavis.com/solved-conjectures/results/grunbaum-even-double-torus/) is recorded in `data/even18.txt`.
* [House of Graphs](https://houseofgraphs.org/meta-directory/snarks) supplies the graph lists. `data/sha256.txt` and `src/cyclic5.py` fix the exact streams. Orders through 28 are packaged. The five compressed catalogue files and the additional cyclic-connectivity-five file total about 8.2 GB and can be retrieved with `src/fetch.py --all`. The script compares SHA-256 before accepting any input.
* The 21 irreducible seed rotations in `data/genus1.alpha` are from [Sulanke, surftri 0.989](https://tsulanke.pages.iu.edu/graphs/surftri/downloads/surftri.0.989.tgz). The seed SHA-256 is `d67449cb5596e85d52ed74dba61e074805fa3ed0037ecea3f76ebe3bb0da27aa`. The original archive SHA-256 is `4c33e12543068a1d6b3094f06cf877cdc8242f46fb7b6a6903d237294a09cd5e`. The published control counts are [A129032](https://oeis.org/A129032). The algorithms are deterministic. Changes of trial order in the coloring routines affect speed only.
* The paper can be built with `tectonic -X compile manuscript/main.tex`. The supplied PDF is a snapshot of this source. `python src/metrics.py --write` rebuilds the quantitative tables from the stored accounts. The result on disk is intended for independent review. No claim of peer review or a complete formalization is made.
