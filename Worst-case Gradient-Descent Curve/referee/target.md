# Read the claim before reading its proof

The submitted `THG.textbook` agrees with THG’s printed claim on the finite-smooth problem, subject to the continuous endpoint values indicated below. Its hypotheses and representation differ from THG’s. The review proves the conversion. The two starting points are [THG's Definition 1](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=5) and [§4.1.3, Conjecture 3](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=22) in the author manuscript. Page numbers here are PDF pages.

## A short inspection path

Read lines 15–54 of [AuditSource](lean/AuditSource.lean#L15), then lines 9–27 of [AuditSourceProof](lean/AuditSourceProof.lean#L9). The first file defines the propositions without importing the submission. The second proves them. Compare the actual exported types in [the external checker's printout](results/expanded.txt#L1). Its underscores after theorem statements suppress proof printing only. Line numbers below refer to the frozen files in this audit.

| Source condition | Review definition | Compiled form to inspect |
| --- | --- | --- |
| [Definition 1, p. 5](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=5), Euclidean space of dimension d | [Space](lean/AuditTarget.lean#L18) | [Line 1](results/expanded.txt#L1) uses the Euclidean norm on `Fin d`, with real scalars |
| Proper closed convex function with values in the reals or positive infinity | [epi](lean/AuditSource.lean#L15) and [Smooth](lean/AuditSource.lean#L21) | [Lines 3–7 and 18–41](results/expanded.txt#L3) use `WithTop Real`, a finite point, closed epigraph and convex epigraph |
| (a) Every pair of supporting vectors, with reciprocal L multiplying the norm of their difference | [subgradient](lean/AuditSource.lean#L18) and [Smooth](lean/AuditSource.lean#L21) | [Lines 8–41](results/expanded.txt#L8). Support is tested against **every** point, with a finite value at the point of support |
| (b) Subtract the lower quadratic and require convexity | [Last conjunct](lean/AuditSource.lean#L25) | [Lines 18–41](results/expanded.txt#L18). Adding a finite negative quadratic preserves the value at infinity |
| [Distance condition, p. 3](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=3) and [gradient method, p. 17](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=17) | [Claim](lean/AuditSource.lean#L38) | [Lines 57–72](results/expanded.txt#L57). A specified minimizer, distance at most R, all sequences, every index less than N, and the scalar h/L |
| [Conjecture 3, p. 22](https://optimization-online.org/wp-content/uploads/2015/03/4814.pdf#page=22), final norm with inverse condition number μ/L | [rhs](lean/AuditSource.lean#L29) and [Claim](lean/AuditSource.lean#L38) | [Lines 42–72](results/expanded.txt#L42). The ordinary norm is evaluated at X(N). The exponent in the first term is the negative of an integer cast. The second term takes the absolute value before the power |
| Upper bound for every run | [claim_checked](lean/AuditSourceProof.lean#L15) | [Line 103](results/expanded.txt#L103) has precisely the closed type `Referee.Source.Claim` |
| Attainment in each positive dimension, stronger than the printed inequality | [Outcomes](lean/AuditSource.lean#L46), [Tight](lean/AuditSource.lean#L52) and [tight_checked](lean/AuditSourceProof.lean#L9) | [Lines 73–105](results/expanded.txt#L73). `IsGreatest` includes membership and domination, with existential choice of both objective and initial point in the attainable set |

### Where apparent extra assumptions go

- The quantifier over a real differentiable representative in `Claim` is **after** the hypotheses on the extended-valued function and **before** the universal quantifier on runs. The representative agrees pointwise, hence is unique and cannot vary with the chosen run. [Source.finite](lean/AuditSource.lean#L129) proves existence. No finite-domain hypothesis is imposed at the initial point.
- The class equivalence is checked via [Source.class_iff](lean/AuditSource.lean#L109), [Class.covers](lean/AuditDomain.lean#L138), [Class.actual](lean/AuditDomain.lean#L171), [Class.standard](lean/AuditDomain.lean#L189), [to_original](lean/AuditEquiv.lean#L62) and [Source.lift_iff](lean/AuditSource.lean#L135). The full-domain proof uses closedness, convexity, a supplied minimizer, a positive finite L and finite dimension. Uniqueness of a subgradient when one exists would be insufficient by itself.
- `Outcomes` includes differentiability. Its inclusion is harmless by the previous point. As a second check the alternative set [Values](lean/AuditTarget.lean#L55) allows arbitrary supporting vectors on a domain. [Source.same_outcomes](lean/AuditSource.lean#L146) identifies the sets exactly. [unroll](lean/AuditEquiv.lean#L75) and [same_values](lean/AuditEquiv.lean#L90) compare the explicit sequence with the iterate in the submitted [compiled theorem](results/expanded.txt#L142).
- `THG.textbook` assumes a complete, nontrivial real inner product space. Each positive finite dimension satisfies this. The review proves the upper bound separately in dimension zero, where the only attainable norm is zero. `THG.textbook` assumes a positive number of updates. [zero_iterations](lean/AuditRate.lean#L85) reduces zero updates to one update with zero step.
- The source has `0 ≤ μ < L`. The gradient method here takes **finite** L. THG also allow L equal to infinity for nonsmooth interpolation. The gradient and normalized iteration in the conjecture need not be defined then. The equal-curvature result in [all_checked](lean/AuditFull.lean#L8) is an extension. No smoothness stronger than a Lipschitz gradient is required.

### Evaluate the fraction as mathematics

For positive μ, positive N and nonzero p = 1 − hμ/L, [printed](lean/AuditSolution.lean#L41) and [its compiled type](results/expanded.txt#L122) show the actual negative integer exponent with no branches. [denominator](lean/AuditEquiv.lean#L126) rules out zero there. It is important that this denominator can be **negative**. Put G equal to the sum of the first N powers of p, starting with the zeroth. Then D = p^N + hG is at least one and

```text
κ D = 1 − (1 − κ) p^N
P   = p^N / D .
```

[regular_denominator](lean/AuditRate.lean#L34), [polynomial_matches](lean/AuditRate.lean#L57), [Source.rhs_eq](lean/AuditSource.lean#L165) and [extension_limit](lean/AuditScope.lean#L32) check the replacement and its limit. At κ = 0 it gives 1/(1+Nh), THG's stated limit. For p = 0 and positive N it gives zero, a removable singularity in the printed expression. For N = 0 it gives one even at p = 0. The zero-power convention supersedes the p = 0 branch in that case. At h = 0 the terms tie, and for R = 0 all steps have value zero.

### What an independent checker does and does not determine

The [term traversal](results/trace.json) checks that neither extended-valued proposition uses a submitted definition. At the boundary of the submitted namespace, both proofs first reach only `THG.textbook`. Its [compiled type](results/expanded.txt#L142) has no project-specific constants. The [external checker](results/kernel-73.txt) accepts the proof terms and rejects a deliberately changed proof. The separately compiled statement stream is a literal prefix of the stream containing the proofs. These checks rule out a different compiled target being silently substituted for the one shown here. Human review is still necessary to judge whether the independent translation expresses the intended printed mathematics. This audit is a second pass in the same collaboration.
