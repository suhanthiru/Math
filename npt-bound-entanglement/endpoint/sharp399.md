# Four-copy sharp trace-norm bound through 399/1000

This extends the parameter in [graded-four.md](graded-four.md). For every rank-at-most-two complex input on four qutrits and $0\le t=-\alpha\le399/1000$,
$$
 q_4(t,C)\ge (1-t)^3(\|C\|_F^2-t\|C\|_1^2).
$$
In the notation of the graded proof, the new certificate gives the additional inequality
$$
 202^3 E_1+202^2\cdot399 E_2+202\cdot399^2 E_3+399^3 E_4\ge0.
$$
Its left side is $1000^4/(399)$ times the difference in the theorem at $t=399/1000$. Divide by $399^3$ and use monotonicity in $x=1/t-2$ as proved there. This confirms the [Mishra–Senthilkumar trace-norm conjecture, Eq. (9.1)](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1215-L1234) on that parameter interval for four qutrits.

All 97 matrices are positive definite, and their compression factors agree entry by entry with the graded ones. Hence equality at $0<t\le399/1000$ for nonzero inputs again requires a phase times a positive operator on one site and three rank-one projectors. For $\|C\|_F=1$ the exact minimum is $(1-t)^3(1-2t)$, with equal nonzero singular values also required for minimizers when $t>0$.

Run with assertions on, NumPy and python-flint.

    python -B verify_graded.py
    python -B verify_curve.py 399 1000
    python -B audit_graded.py

The added file is curve4-399-1000.json.gz, SHA-256 e33bf8a185a75b7f41cd4e6c2b8d13a90aed201be86c200cd90a112b93f3ddf8. See curve399.log. The exact proof uses a common positive denominator of 174 bits and gives zero residuals on 130 coordinates. The numerical search used Clarabel on the cone restricted by the product equality family. The approximate termination status plays no role in the checks.

This is a quantitative minimum within a smaller interval than the [verified nonnegativity range](../draft.md). The endpoint is open.
