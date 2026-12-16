# Final gradient norm referee guide

Read [THG §4.1.3, p. 22](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=22), [the note](../manuscript/note.tex) and [THG.textbook](../lean/THG/Textbook.lean) side by side. The last statement uses standard Mathlib definitions throughout.

| THG condition | Lean interpretation |
|---|---|
| Euclidean space | Choose H to be any positive-dimensional Euclidean space. Lean allows every nontrivial complete real inner product space. The space is fixed before the maximization. |
| Smooth, strongly convex class | Differentiability on H, strong convexity on the whole space with modulus μ and an L-Lipschitz gradient. Here L > 0 and 0 ≤ μ ≤ L. [SmoothSC](../lean/THG/Gradient.lean) uses the actual gradient and a tangent lower bound with quadratic coefficient μ/2. `firstOrder_iff_strong` relates the tangent inequality to strong convexity. |
| Initial condition | A global minimizer s satisfies f(s) ≤ f(y) for every y. The starting x satisfies ‖x−s‖ ≤ R with R ≥ 0. The constraint measures distance. |
| GM iteration | A constant normalized h in [0,2] gives the actual step h/L. [run](../lean/THG/Conjecture.lean) starts at x and subtracts that multiple of the current gradient. `run_iterate` identifies the recursion with the n-fold iterate in `textbook`. |
| Performance measure | `IsGreatest` states both an upper bound on the final gradient norm and an attaining example in H. The subscript 2 in THG is a norm index. The expression has exponent n and scale LR. |

For n > 0 put κ = μ/L and p = 1−κh. The answer is LR times the larger of |1−h|ⁿ and P. Lean takes P = 1/(1+nh) when κ = 0, zero when p = 0, and κ/(κ−1+p⁻ⁿ) otherwise. This is the signed first term printed by THG. Multiplication by pⁿ gives the continuous form pⁿ/(pⁿ + h Σ_{j=0}^{n−1} pʲ). At negative p the quadratic branch dominates. The equal-curvature endpoint extends the original range. For zero steps [sharp_space](../lean/THG/Lift.lean) uses `curve` and gives factor one. The separate stepsize bracket following the conjecture is outside this claim.

## Priority check on 16 December 2026

I searched for the conjecture number, author names, final gradient norm, initial distance, positive strong convexity and odd horizons. [Chikhi](https://arxiv.org/abs/2609.13765) identifies the optimal convex step and [Jones](https://github.com/JD-Jones-ASES/thg-gradient-curve) covers the convex curve. The [literature audit](literature.md) details how previous gap bounds imply even horizons and some odd cases. I found no indexed proof covering the remaining positive-curvature odd cases across the full step interval. This search cannot certify priority. Ask specifically about equivalent interpolation certificates or newer versions.
