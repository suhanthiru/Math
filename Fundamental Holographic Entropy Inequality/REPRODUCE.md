# Rebuilding the computations

The [main verifier](QUICKSTART.md) and `python replay.py` are the primary offline checks. The procedures below let a reader regenerate objects independently, check external proof formats or inspect how the search was conducted. Run commands from the extracted package root, using an unmodified copy for checksum comparison.

## Environment

The main verification was tested with 64-bit CPython 3.12.14 on Windows. It also ran with `-I -S`, which isolates the interpreter and disables site packages. Only optional procedures use third-party Python packages. The tested versions are in [requirements-optional.txt](requirements-optional.txt). The original public SAT repository pins a different PySAT development release. Equivalence here is checked on the actual regenerated formula, allowing CRLF and LF line endings.

Commands with `cc` and `c++` use a GCC or Clang compatible compiler. The shared libraries in these examples use `.so` on Linux. On Windows, use `.dll` instead, omit `-fPIC`, and use `zig cc` and `zig c++` or equivalent. The C searches use 64-bit little-endian data, 32-bit C integers and a population count intrinsic. On x86 with hardware support, `-mpopcnt` speeds up compilation targets that otherwise implement population counts in software. Omit it on other platforms. No compiled executables are included.

~~~
python -m pip install -r requirements-optional.txt
python -c "from pathlib import Path; Path('tmp').mkdir(exist_ok=True)"
~~~

## From the normal to the doubled witness

This optional reproduction uses NumPy and the C source in `code/`. It takes the signed vector from `records/T8.json` and produces a new table without reading the saved map. It requires several hundred megabytes for label domains and graph adjacency. Choose a fresh output filename for another run.

~~~
cc -O3 -fPIC -shared code/hugewave.c -o tmp/hugewave.so -lm
python code/discover_t8.py --lib tmp/hugewave.so --out tmp/rebuilt_T8.bits.gz
~~~

The included C files are nested by inclusion. Compile `hugewave.c` alone, with the other C sources beside it. The procedure is as follows.

1. Enumerate the compatible input masks and the 263,417 compatible integer output counts. Encode outputs by prefixes. For discovery use even-mass candidates, leaving 131,709 labels.
2. Intersect the nine pin balls. Store lists of up to 48 labels explicitly, keeping larger lists implicit. Propagate necessary conditions from small lists.
3. With seed 935, visit inputs in order of increasing domain size, breaking ties randomly. Prefer labels supported by many neighboring choices. Propagate after each choice and roll back failed choices. On the recorded run 35 inputs remained undecided.
4. Repair the remaining neighborhoods by reassigning labels and increasing the weight of repeatedly violated edges. The supplied run used two passes. The bounded heuristic has no role in negative results.
5. Write a table and run the independent `boxcheck` verifier. Different compiler or library implementations can alter a heuristic search. The certificate is the resulting map, regardless of how it was obtained.

On the tested platform the regenerated uncompressed bytes, including the header, have SHA-256 `6e3d87c3501ec40676aa65ccf24fa851fd162533944d1dccd569f05367ebe29f`. Compression timestamps and filenames are immaterial. To compare the logical file use

~~~
python -c "import gzip,pathlib; a,b=[gzip.decompress(pathlib.Path(p).read_bytes()) for p in ('tmp/rebuilt_T8.bits.gz','certificates/T8.bits.gz')]; print(a==b)"
~~~

The tight graphs are explicit proof inputs. Their construction used graph search, including trees, joins, and optimization to seek more independent tight rows. Verification reconstructs the entire entropy matrix from the graphs. It does not attempt to reproduce the sequence in which the graphs were discovered. The first 125 rows of the eight-party list use isolated-H versions of the seven-party graph data for \(V'_7\), row 126 uses the additional witness in `V7p_extra.json`, and the last 128 complete the rank. All graph checks include every nonempty region in the prescribed order.

## All pairs of realizable inputs

The obstruction needs more than two words beyond the pins. This optional exhaustive check uses NumPy and a C compiler. It enumerates all 336,698,334,528 unordered pairs in blocks. For each input a 50-bit preferred label is checked against the nine pins. When the two preferences violate the pair constraint, the program searches the two allowed sets with precomputed distance balls. The 100-bit table is used only to choose a preference. Every acceptance has an unscaled witness for that pair.

~~~
cc -O3 -fPIC -shared code/pairs8.c -o tmp/pairs8.so
python code/pairs8.py --lib tmp/pairs8.so --seconds 7200
~~~

This used about 1.7 GB of working memory and took about 18 minutes with hardware population count. A timeout returns no conclusion. The optional `--prefix` argument checks only an initial segment and is for timing tests. The result is independent of the proof that no single assignment works globally.

## SAT inputs and proof checking

[Hippeläinen's repository](https://github.com/ahippelainen/unscaled-contraction-public/tree/8ec61d91d6f62b469822fe5cd6d776abf19da435) was pinned at `8ec61d91d6f62b469822fe5cd6d776abf19da435`. The minimal upstream Python generator and its license are in `third_party/hip/`. Its `U6 1 realizable` computation uses the identity group. The formula has 580 points, 316,965 variables and 489,440 clauses. The doubled positive map in the small controls was independently checked after converting the upstream TSV. The DRAT proofs were produced locally.

For the large refutations use [drat-trim](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985). The tested solver for writing external proofs was CaDiCaL 2.1.2. No solver is needed to check a proof that is already in the package. The following commands assume a POSIX shell and a compiler named `cc`.

~~~
git clone https://github.com/marijnheule/drat-trim.git tmp/drat-trim-src
git -C tmp/drat-trim-src checkout --detach 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
cc -O3 -Dgetc_unlocked=getc tmp/drat-trim-src/drat-trim.c -o tmp/drat-trim
python replay_unsat.py --drat-trim tmp/drat-trim
python replay_unsat.py --regenerate --drat-trim tmp/drat-trim
~~~

The second run needs NumPy and PySAT. The script writes fresh CNFs under `tmp/`, compares them with the stored formulas, then checks the original formula and proof. Names can be selected individually. The six cases are `T8`, `e22red`, `e23`, `u6local`, `U6` and `F7_interval`. For `e23` the simplified CNF already contains an empty clause. The pinned external checker prints `s VERIFIED` with a special nonzero code in that case. The script also checks the empty clause directly.

For the small T8 formula one can run `python code/t8_cnf.py` without any third-party dependencies, or run `drat-trim certificates/T8.cnf certificates/T8.drat`. A fresh proof can be generated with `cadical --no-binary -q certificates/T8.cnf tmp/new.drat`. The solver's UNSAT exit code is 20.

The general encoder in `code/encode.py` represents counts with order variables. A pair of matching literals contributes zero, opposite literals contribute one, and a fresh difference literal is forced true on a disagreement. The upper bound on the sum of these difference literals is then exact for existence. A solution can always set each difference to the actual exclusive OR. Fully repeated unit blocks are sorted by prefix. A reduced right coefficient instead repeats a single literal. A fixed pair of pins at equal input and output distance forces every intermediate output coordinate shared by the endpoints. Subset calls include the pins and all ambient pairs. Full boxes and the indicated compatible domains use the shortest-path proof of the manuscript.

## Lean

Use [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0). No mathlib build is needed. The script uses an empty project import path for each run. Add `--lean` to specify a local executable.

~~~
python check_lean.py
python check_lean.py --supplement
python check_lean.py --supplement --bitvectors
~~~

The last option additionally runs `FourStars.lean` and `Lifted.lean` using `bv_decide` and the CaDiCaL executable in the Lean distribution. The printed axiom reports for those *two optional checks only* include a native computation axiom. The 19-word proof in `T8.lean` has no such dependency.

The full archive includes the generated Lean modules for validity and facet rank. To check them directly, run the following commands with Lean on your path. Pass `--lean /path/to/bin/lean` if needed.

~~~
python check_kernel.py --part core --jobs 1
python check_kernel.py --jobs 4
~~~

`--part core` tests the common modules and obstruction. `--part validity` and `--part facet` each check one of the two large proofs. Each Lean process can use 2.5 GB, so lower `--jobs` if memory is short. Allow several hours for the full build. A different or corrupted table can only pass if it still proves the required property. To regenerate the supplied data in a separate working copy, use `python code/gen_table.py` and `python code/gen_facet.py`.

To regenerate the derived Lean sources in a working copy, use the following commands. They rewrite the corresponding files.

~~~
python code/emit_bounds.py --generate
python code/emit_t8.py
python code/emit_colors.py
python code/emit_bv.py
python code/emit_bv.py --lifted
~~~

## Six-party catalogue replay

The [Hernández-Cuenca catalogue](https://github.com/SergioHC95/Holographic-Entropy-Cone/tree/695490ac7799b6e1affe47dc0d9da7b81e8890e8) is pinned at `695490ac7799b6e1affe47dc0d9da7b81e8890e8`. Its large data shards are not redistributed here. This optional stage uses Git, the upstream checkout, zstandard and a C++17 compiler. It may take hours. Run it in an extracted package that has no existing `sources/hec` checkout.

~~~
git clone --filter=blob:none --no-checkout https://github.com/SergioHC95/Holographic-Entropy-Cone.git sources/hec
git -C sources/hec sparse-checkout init --cone
git -C sources/hec sparse-checkout set data/n=5 data/n=6 src/hec/_native
git -C sources/hec checkout --detach 695490ac7799b6e1affe47dc0d9da7b81e8890e8
c++ -O3 -std=c++17 -fPIC -shared -Isources/hec/src/hec/_native code/audit.cpp -o tmp/audit.so
python code/audit.py 4 0 0
python replay.py sample six
~~~

`audit.py` uses the upstream closure primitive only to decode that representation. The C++ code independently reconstructs compatible words, checks terminal images, and verifies induced weighted edges. The wrapper checks the checkout revision, the row matching and the cryptographic identifiers of loaded shards, inequalities and proofs. The arguments give the worker count, an optional row limit (zero for all), and whether to resume from `tmp/audit6.progress`. The listed command ignores any previous progress. Use `4 0 1` for an interrupted replay of the same pinned inventory.

Rows are zero-based. `records/audit6.json.gz` gives the 88,117 integral seeds by row and proof kind. The 44 other rows appear with their exact primitive inputs in `records/nonunit.json`. Their replacement maps are included under `certificates/six/`. The total of 88,161 refers to the pinned list. The computation does not assert that the list exhausts every facet. To regenerate the smaller inventory exports, `python code/catalogue.py` writes fresh records and `tmp/all6.jsonl`. The bounded sample orders rows with stored scale greater than one by left support size, total support size, total absolute coefficient sum, then row number.

## Manuscripts

The two PDFs share the source in `paper/`. With a normal pdfLaTeX installation including TikZ and the packages in `header.tex`, run each document twice from that directory to resolve cross-references. The source uses no shell escape.

~~~
cd paper
pdflatex -no-shell-escape -halt-on-error facet.tex
pdflatex -no-shell-escape -halt-on-error facet.tex
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
~~~

The short PDF corresponds to `facet.tex` and the extended PDF to `main.tex`. No public upload or email is part of these procedures.

## Compare the printed inequality and replay with Nanoda

The full research ZIP already contains the generated modules. In a fresh extraction, skip regeneration unless auditing the generators. Replace /path/to/bin with the Lean 4.36.0 bin directory. On Windows use lean.exe for the first executable. Use a new directory for each build.

~~~
python check_files.py
python check_normal.py
python check_kernel.py --lean /path/to/bin/lean --jobs 4 --keep tmp/review
python check_nanoda.py tmp/review --bin /path/to/bin
~~~

The second checker uses leanexport 3.1.0 and Nanoda 0.4.17. It exports only the dependency closure of each named theorem, checks the three-axiom allowlist and requires the checker to print the requested declaration. The input still depends on the exporter. To check just the obstruction add `--module T8` to the last command. The other choices are `T8Facet` and `Validity`. The large computations can require substantial memory and time. An exporter failure or resource limit gives no verdict.
