# A holographic facet without an unscaled integer contraction

The primitive eight-party normal \(T_8\) defines a facet. It has **no integer contraction at multiplier one**, even on realizable inputs with every repeated left term merged and every right coefficient split into units. A map exists on those inputs at multiplier two. This answers [Grimaldi, Headrick, Hubeny and Shteyner, §9](https://arxiv.org/html/2612.19239v1) in the static graph model.

[Research note](output/pdf/T8-note.pdf) · [Extended manuscript](output/pdf/T8-research.pdf) · [Quick verification and the normal](QUICKSTART.md) · [Conventions and sources](records/question.md) · [Unsent outreach draft](outreach.md)

## Verify the answer first

Extract the full directory tree. From its top level use normal Python 3.11 or later with assertions enabled. The first two commands use only the standard library. The first command needs no data files.

~~~
python verify_t8.py obstruction
python verify_t8.py
~~~

The first command tests 19 words against nine terminal pins and all 171 ambient distances. It branches on literal subsets of the output pin, keeping the repeated bits separate. The second also verifies a map on 820,608 inputs with 6,863,104 edges and 37,904 images, then computes 64,770 graph cut values and the signed determinant \(9\cdot 2^{270}\) on 254 tight rows. A strict star gives the remaining dimension. These three checks establish impossibility, validity and facet rank. Their inputs fit in the compact archive. The main theorem does not rely on the completeness of a catalogue.

For the obstruction alone, let \(z\) be the count for \(ABDGH\) at the input where precisely \(ABEG,ABEGH,ACDGH\) are active. A contraction at multiplier \(m\) requires \(m\le 3z\le 2m\). At \(m=1\) this is impossible. The following independent routes are included.

~~~
python code/star_sums.py
python code/emit_bounds.py
python code/star_check.py
python code/t8_cnf.py
python check_lean.py
~~~

* `star_sums.py` builds the two nonnegative linear combinations from the three-cycle argument. `emit_bounds.py` expands every summand and checks cancellation in the original slot coordinates.
* `star_check.py` constructs a map after each of the 19 one-word omissions on the entire 54-word star box, then checks all ambient pairs and pins. This proves that within that box a subset is obstructed precisely when it contains all 19 words.
* `t8_cnf.py` reconstructs all 346 variables and 9,434 clauses, the correspondence with actual bit labels, and the four reverse-unit-propagation steps. The external DRAT format is provided as well.
* `check_lean.py` compares the supports and output permutation, then builds five source files in a fresh import directory. Only this last command needs Lean, tested with **Lean 4.36.0**, revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Pass `--lean /path/to/lean` if necessary. `T8.noIntegerContraction` proves the negative assertion from the explicit 27 weighted inputs, 50 raw output slots, compatibility, pins and ambient distances. `T8.doubled_edges_suffice` proves the shortest-path reduction. `T8.graph_validity` deduces the original inequality on finite integer-capacity graphs from the doubled table conditions. These three theorems use only `propext`, `Classical.choice` and `Quot.sound`.
* `check_kernel.py` (optional, several CPU-hours) formalizes the remaining two checks in Lean, by kernel evaluation only, without `native_decide`. `T8.valid` proves the inequality on every finite integer-capacity graph: the generated modules in `lean/Table` hold the 37,904 images, and 11,520 kernel units check every legal input and all 6,863,104 edges. `T8.facet` proves facet rank: each of the 254 graphs in `lean/Facet` has all its cut values certified (a flow from below, a shore from above) and is tight. The 254 vectors are linearly independent via an integer matrix \(A\) with \(MA=192I\). The star on ABCE has positive slack. Both theorems use only the three standard axioms. `code/gen_table.py` and `code/gen_facet.py` regenerate the data; they are not trusted, since Lean proves soundness for arbitrary data.

### Query a map

The first command below reads the doubled table at the word used in the proof. The next two commands evaluate a common-threshold extension on arbitrary primitive inputs at multiplier 12. This is an upper bound for both fixed full-cube presentations. The first support in each list is the low bit. Each output count specifies that many initial ones followed by zeros in its block.

~~~
python code/t8_query.py --active ABEG ABEGH ACDGH
python code/t8_query.py --domain merged --mask 0x221
python code/t8_query.py --domain unit --mask 0x105050d
python code/t8_query.py --test
~~~

For the full cube, the program counts and folds the left bits and evaluates six compatible masks. The sum of their input distances equals six times the folded distance. The output is consequently nonexpansive at multiplier 12. The proof is in the extended manuscript. The test checks every pin and the scalar identities, then tests 1,000 sample pairs.

## Reproduce the extended results offline

~~~
python replay.py
~~~

This standard-library command replays the following groups. It writes the intermediate five-party cell list under `tmp/`. A full run takes several minutes on a typical workstation. The scripts stop on a failed check. To select groups give their names after the script, for example `python replay.py controls eight`.

| Group | Scope |
|---|---|
| `controls` | MMI, equations (22) and (23), Hippeläinen's \(U_6\), the doubled map and one-word exclusions. Positive controls also use every ambient pair. |
| `eight` | A second T8 map verifier, graph flow and modular rank routines, the 19-word arithmetic and SAT proofs, the separate 26-word obstruction that omits the H pin, and the precursor \(W_8\). Only a lower bound of 251 on the tight rank of \(W_8\) is used. |
| `projections` | All nine one-terminal and 36 two-terminal restrictions of \(T_8\), including removal of the purifier. The first have full merged maps, the second full unit maps. |
| `facets` | The \(F_7,V_7,V'_7\) proofs, tight ranks, intermediate grids, explicit doubled constructions, and the 128 ways to split the seven inputs in the common interval. |
| `examples` | More examples from the literature. See the manuscript for the twelve even-multiplier equivalences and the scope of each SAT and table test. |
| `sample` | Full unit maps for the fixed 24-row six-party sample. `records/first.json` includes the exact primitive vectors, proof scales and row identifiers. |
| `six` | All 44 replacement tables for fractional catalogue seeds. Replaying the other 88,117 seed programs requires the pinned upstream files described below. |
| `five` | Both stages of the five-party lattice proof. The last line of the calculation reports 201,580 cells, index sum 339,563, 137,983 nonzero residues, maximum index 7 and maximum height 13. |

The main checker and the large replay are intentionally separate. `verify_t8.py` uses augmenting paths and fraction-free elimination. The large replay uses blocking flows, modular row reduction and a different input enumeration. The graph entries and the coefficient lists are exact integers. No floating-point optimization result is needed to trust any accepted table or rank.

### Construct a map through five parties

For any integer normal \(Q\) on at most five named parties, let \(P\) consist of parties whose signed occurrence total is odd. A merged realizable integer contraction exists if and only if \(Q-S(P)\) is valid. In this case a full unit map exists. The command below takes the coefficients as written, including any common factor. It accepts `O` for the purifier.

~~~
python code/build_five.py 3 "A+B+C+ABC>=AB+AC"
python code/build_five.py 3 "2A+2B+2C+2ABC>=2AB+2AC" --cube
~~~

The first produces a graph violating the adjusted inequality. The second constructs a unit proof and verifies the entire input cube. `--word` evaluates a single unit word. `--cube` is for small examples. The feedback construction terminates by periodicity.

For a separate C++ cross-check of the five-party arithmetic, first run `python replay.py five`. Then compile `code/five_cells.cpp` as C++17 and run the executable from the package root. It reads `tmp/five_cells.txt` and checks the integer residues using adjugates.

## File and metric conventions

Terminals have the displayed order with \(O\) last. An entropy vector has \(2^n-1\) entries ordered by increasing cardinality, then lexicographically, avoiding \(O\). Complement any set containing \(O\). The positive coefficients form the left side. Gcd one is tested for facet normals. Graph vertices use zero-based indices, terminals first, with undirected integer-capacity edges.

For a fixed left presentation, multiplier \(k\) multiplies its weights by \(k\) and gives a right term of primitive magnitude \(b\) exactly \(kb\) unit slots. At multiplier one, failure with merged left and fully split right rules out every positive integer partition of the given coefficients. Relabeling and purification are isometries. The result does not quantify over arbitrary rational subdivisions or extra common terms. The distinction between fixed inputs and fully splitting both sides after scaling matters on the full cube.

In a `.bits.gz` file, decompress one JSON header line and read fixed-size little-endian rows. The header gives the signed normal, multiplier, steps, groups and format. The first left support varies fastest. Each coordinate varies from zero to its scaled coefficient in the indicated step. Retain a word only when within each group the active regions intersect pairwise and an active region forces each strict superset full. The first right block occupies the low bits. The verifier checks unused high bits, exact row count, all pins and induced edges. It does not need output blocks to be sorted.

The manuscript proves that the induced edge metric on these boxes equals the ambient metric. Equal-step groups also admit a nonexpansive folding of the whole grid. An all-endpoint domain imposing compatibility across unequal steps is the realizable domain. A table on this domain does not by itself imply a map on the full cube at the same scale. Negative tests on arbitrary subsets use the ambient distance directly.

The other formats are explicit JSON mass tables and the all-input `F7_full.u64.gz` file. The latter uses a 64-bit little-endian integer at each input mask. `P7split` and the suffix `half` in intermediate certificates refer to left presentations. See the calls to `boxcheck.data` for their exact steps and groups.

## Optional reproduction and inputs

[Rebuilding the searches, SAT proofs, Lean files, upstream audit and manuscripts](REPRODUCE.md) gives commands and pinned versions. The default replay has no network, Python-package or compiler dependencies. All proofs of impossibility use exact deductions. No search timeout or symmetry assumption is counted as evidence of a negative result.

The first 125 tight graphs in `T8_tight.json` adapt Hippeläinen's \(V'_7\) graph data by adding an isolated terminal. The primary literature, catalogue revisions, and the extra graph witnesses are identified in the manuscript. The [MIT notice](third_party/Hippelainen-MIT.txt) accompanies the adapted data and the included upstream generator.

## Referee checks

The full archive contains the [statement map](STATEMENT_MAP.md), all generated Lean inputs and the two generators. Use CPython 3.12.14 and Lean 4.36.0. The default Python verification took about half a minute in a previous local run. Allow several hours for the full kernel build. See [reproduction instructions](REPRODUCE.md) for a separate Nanoda replay.
