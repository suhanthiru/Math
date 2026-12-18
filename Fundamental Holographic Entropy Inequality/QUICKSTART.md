# A facet without an unscaled integer contraction

**Main result.** The eight-party primitive normal \(T_8\) has no integer
contraction at multiplier one. This holds even on the realizable domain with
all left repetitions merged and all right coefficients split into units.
Multiplier two suffices on this domain. The normal defines a facet of the
static graph entropy cone in 255 coordinates.

## Reproduce the result

From this directory run the following with Python 3.11 or later. The checker
uses the standard library and reads only the two certificate files. No solver,
network access, build step or package installation is needed.

~~~text
python verify_t8.py
~~~

Individual tests are available as `python verify_t8.py obstruction`,
`python verify_t8.py map` and `python verify_t8.py rank`.
The first test needs no files apart from the script. A successful run
exits with status zero.

For file integrity run `python check_files.py`. Run `python check_normal.py`
to compare the two printed sums in `paper/normal.tex` with both the literal
Python supports and the Lean occurrence lists. To read the doubled output
at the word in the proof, use the following command.

~~~text
python code/t8_query.py --active ABEG ABEGH ACDGH
~~~

## The inequality

Use named terminals A through H and purifier O. A string denotes the entropy
of the indicated subset. Each leading digit is a coefficient. Read each
side as a sum. The lists here are also in the checker.

~~~text
  ABC 2ADE 2AFG CDG CEF 2CEG ABCH ABEG ACDG ACEF BDFH BDGH
  BEFG 2BEFH 2BEGH CDFH CEGH 2DEFG 2ABDFH ABEGH ACDGH ACEFH
  BCDEF BCDEG 3BCDFG 3BCEFG BCFGH
>=
  B 3C 2E 3G AB 2AD 2AF BH CD CE CH 2DF 2DG 2EF EG FH
  ABH BDH BEF BEG BEH EGH 3ACEG 3BCFG ABDGH ABEFH ACDFH
  BEFGH 4BCDEFG BCDFGH BCEFGH 2ABCDEFGH
~~~

## What the verifier proves

1. **Impossibility.** There are 27 distinct left supports with total weight
   38 and 32 distinct right supports with total weight 50. For 19 input
   words, all selected sides of terminal splits intersect pairwise. All 19
   are on shortest paths between the pins O and A. Those pins have distance
   14 on both sides. Every image must therefore use only the 14 output bits
   containing A and have the same mass as its input. The checker enumerates
   all \(2^{14}\) possibilities without sorting identical terms, filters by
   all nine pins and tests all 171 ambient distances. Removing a label
   without a partner at another word cannot remove a solution. Branching
   over every surviving label at a chosen word exhausts the remaining cases.
   There is no assignment. Any map on a finer left presentation restricts
   to equal copies, and any weighted right bit expands to identical unit
   bits. Changing purifier complements individual coordinates. Thus no
   positive-integer partition of these coefficients works on either domain.
2. **Validity.** The table in `certificates/T8.bits.gz` assigns a 100-bit
   output to each of 820,608 realizable input masks, in increasing mask
   order, with left weights doubled. The test checks all pins and 6,863,104
   induced edges. Any two such masks have a shortest weighted path within
   the set. Remove the active regions present only in the first mask in
   order of increasing size, then add the regions present only in the second
   in reverse size order. This preserves nesting and disjointness. Thus the
   edge tests imply every ambient distance bound. In any graph choose the
   inclusion-minimal minimum cuts for the left terms. Cut submodularity
   gives nesting and the two-differences cut bound gives disjointness, so
   each graph vertex has a table row. Applying the table to every vertex
   gives feasible right cuts. Summing the edge bounds with capacities
   proves \(2T_8\ge0\).
3. **Rank.** In `certificates/T8_tight.json`, vertices 0 through 7 are A
   through H, vertex 8 is O, and higher numbers are bulk vertices. Each edge
   is an undirected triple of endpoints and a nonnegative integer capacity.
   The checker computes all 64,770 minimum cuts on 254 graphs, validates
   equality between each flow and cut value, and checks tightness. With
   coordinates in cardinality then lexicographic order, deleting the last
   column gives determinant \(9\cdot2^{270}\) by fraction-free elimination.
   The unit star on A, B, C, E has slack 4. Thus the cone spans 255 dimensions
   and the tight face spans exactly 254.

The gzip stream begins with one UTF-8 JSON metadata line followed by 13-byte
little-endian output words. Left support zero is the low input bit and right
blocks occur consecutively from low to high. The JSON graph file includes
the same signed normal. The verifier builds it independently from the two
strings above.

## Alternative obstruction checks

For a second check, run `python code/t8_cnf.py`. This regenerates and
validates a 346-variable, 9,434-clause finite-domain encoding and verifies
every step of the four-line proof by reverse unit propagation. The dictionary
maps each variable to the zero-based positions of its 1 bits. For a purely
arithmetic check run `python code/emit_bounds.py`. It verifies two explicit
nonnegative sums of the pin, mass and order constraints. At the word with
only ABEG, ABEGH and ACDGH active they give \(1\le3z\le2\) for the count
\(z\) of ABDGH. Run `python code/star_sums.py` to reconstruct the two sums
from the three-cycle proof, or `python code/star_check.py` to verify that
each of the 19 words is indispensable within the 54-word star box.
Run `python code/oa_check.py` for the larger 648-word interval from O to A.
It checks 19 maps with disjoint omission sets. Every subset of at most
18 interval words is covered by at least one of them. Thus 19 is the
minimum size on that interval. The checker also verifies two interval
maps at multiplier three, attaining both endpoint ratios for the
distinguished count. All of these checks use only standard Python.

## Additional constructions

The interval command below constructs and checks an O–A map at multiplier
7 with count 4 for ABDGH at the distinguished input. Add `--table` to
include all 648 rows. The two full-cube commands evaluate the merged map
at multiplier 8 and the primitive unit map at multiplier 12. The full
multipliers are upper bounds. The exact minimum of two concerns realizable
inputs. The last command checks the finite data used by the four-copy
construction and two other extensions.

~~~
python code/oa_scale.py 7 4
python code/t8_query.py --domain merged --active CDG
python code/t8_query.py --domain unit --mask 0x105050d
python code/block_lift.py
~~~

## Formal proofs

With Lean 4.36.0 available on your path, run `python check_lean.py`.
It checks the occurrence lists, the permutation of the output slots and
the doubled pins, then builds the five Lean files from scratch. The theorem
`T8.noIntegerContraction` rules out an unscaled map. The theorems
`T8.doubled_edges_suffice` and `T8.graph_validity` prove the edge reduction
and deduce the inequality on finite integer-capacity graphs from the range,
pins and edge checks of a doubled map. All use only standard Lean axioms.
In this compact archive Python checks the actual table data and the tight
graph rank. The research archive adds the kernel computations for the
map and all graph witnesses, with theorems `T8.valid` and `T8.facet`.

## Context

This addresses the [question of Grimaldi, Headrick, Hubeny and Shteyner,
§9](https://arxiv.org/html/2612.19239v1). The construction starts with
[Hippeläinen's seven-party example](https://hexagonmath.org/2611.00252v1).
The multiplier keeps each distinct left region as one bit and uses
unit right outputs at the chosen scale. The lower bound makes no
equivariance assumption. No assertion about arbitrary rational subdivisions
or adding unrelated common terms is needed.

The first 125 tight graphs are lifted adaptations of the
[V7' graph data](https://github.com/ahippelainen/unscaled-contraction-public/tree/8ec61d91d6f62b469822fe5cd6d776abf19da435)
by Antti Hippeläinen. The MIT notice is reproduced in
`third_party/Hippelainen-MIT.txt`.
