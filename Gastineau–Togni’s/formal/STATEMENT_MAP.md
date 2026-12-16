# Packing theorem referee guide

Compare [Gastineau–Togni, introduction and Conjecture 1](https://arxiv.org/pdf/1711.10906#page=10), [the manuscript theorem](../paper/intro.tex) and [Network.Subcubic](Network.lean). The original question concerns connected simple cubic graphs. The manuscript strengthens it to connected simple subcubic graphs with an optimal fourth class.

| Mathematical condition | Where it enters Lean |
|---|---|
| Finite simple undirected graph | [Catalog](Network/Catalogs.lean) supplies exhaustive lists without repeats for vertices and edges. [Subcubic](Network/Subcubic.lean) gives distinct incident edges per row, at most three per vertex, exactly two distinct endpoints per edge, and at most one edge per pair. `Cubic` requires every row to have length three. |
| Connectedness | `Connected` says every inhabited adjacency-closed vertex set contains all vertices. This allows bridges. The empty graph satisfies the predicate vacuously and has an empty packing. |
| Exceptions up to isomorphism | `Isomorphic` is a bijection on the indicated range preserving and reflecting adjacency. In [Certificates](Packing/Certificates.lean), `P` joins two pentagons by spokes from 0–4 to 5,7,9,6,8 respectively. This is the Petersen graph in two-cycle coordinates. `T` replaces vertex 0 by a triangle on 0,10,11 and attaches the three former neighbors separately, giving Tietze. |
| Three ordinary matchings | A `Paint` assigns an optional hue to each edge. `Proper` ensures equal ordinary hues cannot meet. The edges assigned `none` form F. Restriction to the rest colors G−F, and conversely any such coloring extends by blanks. |
| Fourth class of radius parameter 3 | [Meet, Walk, LinePacking](Network/Line.lean) use incidences in the original graph. Each step changes to a distinct incident edge. Every walk between distinct blanks must have length ≥ 4. Equivalently, the minimum endpoint distance is ≥ 3. Empty classes are allowed. |
| Optimality and degrees | `FullEnds` checks original degree three at both ends of every blank. `Optimal` compares the blank count with every proper partial coloring, including those without separation. Since the output itself is proper, its count equals resistance. |

In [Network.lean](Network.lean), `minimum_packing` gives all three manuscript conclusions. `characterization` also rules out both exceptions even without optimality or endpoint conditions. `gastineau_togni` specializes to cubic graphs. Its unused cubic premise reflects the stronger theorem. The proof does not require a census, an implementation runtime bound or a bridgelessness hypothesis.

## Priority check on 16 December 2026

I searched both authors, the color sequence, Petersen and Tietze, resistance, partial colorings and the cubic and subcubic formulations. [Hou, Wang and Yang](https://arxiv.org/pdf/2502.16962#page=2) prove the claw-free case and summarize the general distance-three result for the fourth class. Here distance four is required. The [research log](../log/research.md) covers earlier computational and structural results. I found no indexed solution of the unrestricted connected cubic case or this optimal subcubic strengthening. Ask the authors about recent manuscripts before asserting priority.
