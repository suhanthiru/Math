# A minimum fourth color class in packing edge-colorings of subcubic graphs

[Manuscript (PDF)](output/pdf/packing.pdf) · [LaTeX](paper/main.tex) · [Lean proof](formal/Network.lean) · [Mathlib statement](interop/MathlibPacking.lean) · [Research record](log/research.md)

**Result.** Let r(G) be the fewest edges that must be removed from G to allow a proper three-edge-coloring. In every finite connected simple graph of maximum degree at most three other than the Petersen and Tietze graphs, the deletion can be made with exactly r(G) edges pairwise at distance at least four in the original line graph. Both ends of each deleted edge have degree three in G. These edges form the fourth class. Neither exceptional graph admits such a packing even if size and degree requirements are dropped.

This proves Conjecture 1 of [Gastineau and Togni](https://arxiv.org/abs/1711.10906). The manuscript is a research draft and has not been independently peer-reviewed. The full main result, including the two obstructions, has a Lean 4 proof. The census, running-time argument and implementation are separate from that proof. See the [formal guide](formal/README.md) and [Mathlib guide](interop/README.md) for the exact statements and scope.

**Other results.** The conversion algorithm takes an arbitrary proper partial three-edge-coloring to a packing with at most its initial number of blanks in quadratic time. Resistance is additive across bridges. An optimal packing can keep all feasible missing colors at deficient vertices and keep every special endpoint at distance at least two from any one specified deficient vertex. If deleting a set S of edges leaves resistance unchanged, we can preserve its colors from any minimum coloring, keep all edges meeting S ordinary and protect one such neighborhood per remaining component. In particular we can retain all bridge colors and protect both ends of a specified bridge and one end of every other bridge simultaneously.

**Census.** A separate census verifies optimal packings of all **1,590,900** isomorphism classes of connected simple cubic graphs on 24 vertices having a bridge. The minimum fourth class has size two in 1,588,708 classes, three in 2,185 classes, and four in seven classes. The [cycle-rank bound](paper/cyclerank.tex) gives 3r(G) ≤ |E| − |V| + 1 for every connected simple subcubic graph. Classifying equality and one unit of slack gives the seven graphs directly. A separate test covers all 1,142,786 connected simple graphs through 16 vertices with degrees in {2,3}.

[Sharpness](paper/sharpness.tex) answers Question 3.8 of the same paper. There are arbitrarily large connected bridgeless simple cubic graphs with no (1,1,1,k)-packing edge-coloring for every k ≥ 4. For k = 3 there are just the two exceptions. For a Petersen inflation of a connected simple cubic graph of order t, every (1,1,1,3)-packing has exactly t special edges, and at least t/2 unordered pairs of them have line-graph distance exactly four. This lower bound is attained.

[Statement map and priority check](formal/STATEMENT_MAP.md)

## Start here

Allow about 15 seconds for the quick checks on a comparable machine (CPython 3.12.14 locally). Use Python 3.12 with assertions enabled. Run from the directory containing this file, before regenerating any files. These commands use only the Python standard library.

```sh
python src/release.py --verify
python reproduce.py --quick
python src/construct.py results/c10.g6 --stats
python src/verify24.py --extract 0
```

The first command checks the supplied hashes. The second enumerates the dense words, checks the finite table and expansion witnesses, checks both SAT refutations, and exercises the constructive algorithm and sharpness examples. The last two show how to obtain individual graph and coloring records.

`src/construct.py` takes a graph6 file or `-` for standard input. Each line can have an optional initial color word after the graph6 string. Edges are increasing endpoint pairs in lexicographic order, with vertices numbered from zero. Digits `0,1,2` are ordinary colors. Digit `3` means uncolored at input and special at output. Output is the graph6 record and a color word, or `UNSAT` for one of the two exceptions. The program checks that the input is connected, simple and subcubic. Colors can change on previously colored edges. Starting from a minimum partial coloring gives a minimum packing. With no input word it starts from the all-blank coloring, with no guarantee of minimizing the fourth class.

For a vertex of degree at most two, `python src/construct.py INPUT --root X` protects X and all its neighbors. For a bridge UV use `python src/bridge_roots.py INPUT --bridge U V`. For instance the following works with the first certificate from the 24-vertex census.

```sh
python src/verify24.py --extract 0 | python -c "import sys; print(next(sys.stdin).strip())" | python src/bridge_roots.py - --bridge 0 5
```

The function `bridge_roots.convert(n, edges, initial, cut=..., roots=...)` also accepts any nonempty subset of bridges and at most one named vertex of resulting degree at most two in each component after deletion. The bridge colors may change with an arbitrary input. To preserve them, supply a minimum partial coloring and add `--keep-colors` on the command line or `keep_colors=True` in Python.

For any set of edges whose deletion leaves resistance unchanged, `boundary.fix_edges(n, edges, word, fixed, roots=...)` keeps all fixed edges and all edges touching them ordinary, retains the fixed colors, and protects one optional root per remaining component. The function `boundary.preserve(n, edges, word, missing, root=...)` takes the reserved colors at each vertex and an optional root. Each set `missing[v]` has size three minus the degree of v and consists of colors absent at v in the input. Both routines require a minimum starting word. They do not test optimality or the condition on resistance. The [tests](src/test_joint.py) give examples.

Use `python reproduce.py` for the full standard-library checks, including the stored mass identities and all side and small cubic witnesses. To reconstruct and check every joined order-24 representative individually, use `--mass` with the optional packages below.

## Compile the proof

Install the version of Lean from `formal/lean-toolchain`, or use elan with that toolchain. No Mathlib download is needed for the main proof.

```sh
cd formal
lake build
lake env lean --run Replay.lean
cd ..
```

`lake build` checks the proof. The optional last Lean command sends the compiled safe, total declarations through the Lean kernel again over Init and Std. Both operations can take tens of minutes. The [optional Mathlib interface](interop/README.md) presents the result in terms of the library's `SimpleGraph`, `IsRegularOfDegree`, `lineGraph.dist` and `Fin 4`.

## Rebuild and audit the computations

Use a fresh copy for regeneration. The script overwrites generated data. It prints the exact subprocess commands. Use a Rust compiler supporting the 2021 edition. There are no crates to download. The PDF uses pdfLaTeX, Latin Modern, microtype, TikZ, enumitem, fancyhdr and standard LaTeX math, table and hyperlink packages.

```sh
python -m venv .venv
# POSIX
. .venv/bin/activate
# In PowerShell use .\.venv\Scripts\Activate.ps1 instead
python -m pip install -r requirements.txt
python reproduce.py --regenerate --mass --stress --root-limit 19 --switches --replay --pdf
```

The local toolchain was CPython 3.12.14, rustc 1.97.0, Lean 4.24.0 and MiKTeX. Color choices, SAT proof order, line endings and PDF timestamps may vary across systems. The checks verify the mathematical constraints. These flags can be combined.

| Option to `python reproduce.py` | Action |
|---|---|
| `--quick` | Skip the large census checks. |
| `--regenerate --quick` | Regenerate the solver tests, full dense enumeration, table and Lean data using the shipped small cubic inputs. |
| `--regenerate` | Also regenerate the cubic catalog through 18, bridge sides through 19, order-24 representatives and the small-cubic constructive outputs. |
| `--mass` | Rebuild graph objects and check every class, canonical form, automorphism order and joined coloring using igraph and independent line walks. |
| `--stress` | Add exhaustive small tests of prescribed colors, roots and their combination, fixed edges and bridges, independent minimum-deletion searches, the cycle-rank check through order 16, the distance-five search and large conversion trials. Requires the optional packages. |
| `--root-limit 19` | With `--stress`, extend the blank and minimum rooted conversion trials from side order 17 through 19. The optimum certificates through 19 are checked in either full run. |
| `--switches` | Exercise switches on minimum colorings and search planted configurations. |
| `--lean` | Run `lake build` in `formal`. |
| `--replay` | Build the proof, then run the kernel replay. |
| `--mathlib DIR` | Build the proof and check the optional interface against a built Mathlib v4.24.0 tree. |
| `--pdf` | Typeset twice and copy the manuscript to `output/pdf/packing.pdf`. |

## Proof and certificates

The small calculation in the paper visits **499 prefixes** in four trees. Run `python src/anchors.py` to check the prefix counts, 66 surviving words and their expansion to the 310 words of the independent enumeration.

- [Switching](paper/switching.tex) derives the geometry of defect cycles and controls direct links and contacts through a common neighbor. [Selection](paper/selection.tex) chooses representatives on the sparse cycles. [Dense pairs](paper/dense.tex) finishes the induction. [Construction](paper/algorithm.tex) gives the proof of the conversion and its time bound. The [verification section](paper/verification.tex) explains the audits and bridge argument.
- `src/dense.py` grows normalized words one slot at a time. `src/full_pairs.rs` independently examines 113,913,690 dense placements, with no prefix pruning, and writes the 310 surviving words to `proofs/words.txt`. `src/pairs.py` uses normalized link supports. `src/audit_local.py` expands the 16 symmetry representatives and checks 33 chord variants and 12 Tietze expansions by all-pairs distances. `proofs/local.json` gives the local actions. In the printed words a dash means no link and `a` means 10. Lean shifts each symbol by one and uses zero for a dash.
- `src/exact.py` uses four variables per edge, computes the line graph, runs Glucose 4 and compares with subset enumeration on 224 small inputs under three restrictions. `src/check_unsat.py` parses the raw graph6 files, reconstructs both CNFs using endpoint neighborhoods and checks every proof addition by reverse unit propagation. It ignores deletions and requires the empty clause. The paper's elementary proof and Lean's finite search are independent of these SAT traces.
- `src/verify_construct.py` checks the resulting color words by actual line-graph walks up to length three. It checks the two negative outputs by explicit isomorphism to the SAT inputs. `src/test_construct.py` exercises prescribed colorings and local cases. `src/sharp.py` exhausts ordinary colorings on the nine-vertex block, checks the port distances, and tests the explicit upper-bound pattern on examples through 594 vertices.
- [Boundary colors](paper/boundary.tex) treats missing colors, fixed edges, bridges and two-edge cuts. The programs `src/test_boundary.py` and `src/test_fixed.py` independently enumerate small inputs for the first two results.
- [Extra separation](paper/root.tex) proves the rooted and simultaneous bridge refinements. `src/gaps.py` checks 560 placements and the four remaining symmetry classes. `src/test_joint.py` searches all optimal colorings for every missing-color pattern and every possible root on small examples, then verifies the actual conversion. `src/export_gaps.py --check` compares the data in Lean with all oriented variants of the printed witnesses. `src/test_rooted.py` forces all gap placements and both palettes for every local path operation. `src/test_bridge_roots.py` compares depth-first bridge detection against deletion and checks the stronger endpoint separations by all-pairs distances.
- `src/lower.py` independently rules out better unrestricted partial colorings on all positive cubic inputs through 18 and on every bridge side through 19. When the size bound on three matchings is insufficient, any better partial coloring would have a perfect or near-perfect color class. The checker enumerates that matching and counts unavoidable deletions for the two remaining colors. `src/extremal.py` checks the seven largest cases by deleting bridges and recognizing components.
- `src/rank.rs` generates the connected graphs with all degrees two or three layer by layer. `src/verify_rank.py` checks the labeled totals, isomorphism types, automorphism orders, each optimal packing, both exclusions and the cycle-rank classification independently. See [log/rank.txt](log/rank.txt).
- `src/study.rs` explores unrestricted resistance and the degree and packing constraints on cubic graphs through 18, sides through 19, connected one-edge deletions through 16 and two-edge deletions through 14. `src/radius.rs` probes the stronger distance-five target. `src/switches.py` takes minimum partial colorings, performs individual switches and tests the consequences. `proofs/switches.json` contains examples. `src/planted.py` is a bounded diagnostic only. No experimental cutoff is used to infer a universal statement.

## How to read the bridge census

Cut any bridge. Each connected side has one vertex of degree two, called its root. At order 24 the possible splits are 5+19, 7+17, 9+15 and 11+13. The [coverage proof](paper/verification.tex) includes all edge subdivisions of cubic inputs, root triangle expansions and diamond attachments. A second, independent [counting argument](paper/bridgecount.tex) uses labeled graphs with marked bridges.

| Path | Contents |
|---|---|
| `results/cN.g6`, `.aut`, `.pack` and `.min` | Connected simple cubic representatives of order N through 18, automorphism orders, constructive outputs and separately optimized outputs, in matching row order. |
| `results/hN.col` | A minimum coloring per occurrence of a rooted side, in the deterministic order of `halves` in `src/graph.rs`. The 1,369,011 occurrences through 19 include repetitions. |
| `proofs/extreme24.tsv` | All seven resistance-four graphs with their zero-based census rows, graph6 strings and optimal colorings. |
| `proofs/bridge_roots24.tsv` | Two minimum colorings per choice of a specified bridge on each of these seven graphs, indexed by census row and the two ends. The last column retains all bridge colors of the witness in `extreme24.tsv`. |
| `results/bridges24.tsv` | A row per unrooted isomorphism class. The five columns give the smaller side order s, zero-based indices in the side streams of orders s and 24−s, number of bridges and automorphism group order. |
| `log/` | Verification logs and notes on the experiments and proof development. |

Each side record stores (3N−1)/2 colors in lexicographic edge order. Four colors fit in one byte, with the least significant two bits first. Each record starts on a new byte. `src/verify_bridge.py` independently reconstructs each side and verifies every coloring, including a distance of at least two from the root to each special endpoint. It invokes the matching lower bound for each one. Joining the two colorings permutes ordinary colors to align the missing ones at the roots and preserves optimality.

`python src/verify24.py` checks all stored bridge-count mass identities. `python src/verify24.py --independent` also rebuilds each graph, joins and checks its colors, and reruns BLISS canonical labeling, VF2 automorphism counting and bridge detection. The labeled counts by number of bridges provide a coverage check independent of the generator. `--extract i` shows one graph and packing using zero-based data row i.

Use `python src/release.py` to rebuild the distribution in `dist/packing-research.zip` and recompute `SHA256SUMS`. Compilers, library caches, temporary files and virtual environments are excluded.
