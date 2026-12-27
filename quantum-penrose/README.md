# A fixed-mass test of the quantum Penrose inequality

Start with [the four-page note](note.pdf). Section 1 gives the hypotheses and entropy prescription before any comparison. The [LaTeX source](note.tex) and [technical checks](methods.md) accompany the note.

## Replay

Use Python 3.11 or later. Only the standard library is needed. The checked run used Python 3.12.10 on Windows. Run these commands from the directory containing this README.

~~~powershell
python -B reproduce.py --check
python -B sensitivity.py --check
~~~

The first command checks the published scaling, ray integration, Gaussian-mode entropies and mass budget. The second computes the central entropy change independently in decimal arithmetic, verifies the physical field marginal by an explicit mode rotation and tests partial capture and nonround enclosures. Both compare every saved output field within numerical tolerances. Omit --check to regenerate the files under [results](results/). Neither script uses the web or an external data set. To rebuild the PDF with a standard TeX installation, run the following command twice inside this directory.

~~~powershell
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error note.tex
~~~

| File | What to verify |
| --- | --- |
| [unruh.csv](results/unruh.csv) | The frozen-metric arrival interval. The ratio to $R\ln x$ tends to 4. This is not an entropy coefficient. |
| [endpoint.csv](results/endpoint.csv) | Terminal area at unit curvature and the curvature reached at a logarithmic area, in Planck units. |
| [packet.csv](results/packet.csv) | Entropy per pair, fixed-mass change, total gap and relative rms energy versus correlation. |
| [ray.csv](results/ray.csv) | Pulse integral, inward radial displacement and remaining packet entropy along the future sheet. |
| [summary.json](results/summary.json) | Parameters, energy fraction, comparison scales and integration diagnostics. |
| [enclosures.csv](results/enclosures.csv) | Six nonround graphs and a round control. Check $\eta\ge 1-p$ and the area ratio against its lower bound. |
| [transmission.csv](results/transmission.csv) | Equal passive loss in both fields. This is an entropy sensitivity check with the background held fixed. |

## What is established

- **Published estimate.** In the null-shell Unruh example, the missing ingoing entropy yields a positive gap of order $\ln(R/\ell_P)$. The published approximation does not specify its coefficient or prove the global minimum for that state.
- **Derivation in this project.** In the early-infall model the sole state change introduces inter-field correlations at fixed individual states. The increase of the gap equals the mutual information, a standard identity. The model-specific work consists of a mixed Gaussian preparation, its future-sheet reduction, and an explicit check of marginality, propagation and minimality for arbitrary smooth enclosures on one slice.
- **Numerical evidence.** At $n=1$ and $\varepsilon=0.2$ the increase is $0.0202375597159504$ nats per pair. There are 1,000 pairs in the example. The high carrier frequency makes the absolute model inequality loose. The small change at fixed energy is the quantity of interest.
- **Open.** A continuum calculation would have to locate the actual quantum marginal surface and control the renormalized vacuum terms, scattering, endpoints and restriction to null sheets. The packet model gives no proof or counterexample to the general conjecture. These derivations are not a claim of priority.

## Source audit

Printed page numbers below refer to the linked arXiv versions. The research workspace also retains both PDFs and text extractions under sources/ for local checks. Formulae should be read in the PDFs, since text extraction loses signs and fractions. The publisher links identify the papers.

1. R. Bousso, A. Shahbazi-Moghaddam and M. Tomašević, [Quantum Penrose Inequality](https://arxiv.org/abs/1908.02755v2), [Phys. Rev. Lett. 123, 241301](https://doi.org/10.1103/PhysRevLett.123.241301) (2019). [PDF](https://arxiv.org/pdf/1908.02755v2), pp. 3–4, Eqs. (8)–(9). The Letter illustrates a perturbation of the extended solution. The one-ended collapse calculation in the note uses the detailed paper.
2. The same authors, [Quantum Information Bound on the Energy](https://arxiv.org/abs/1909.02001v1), [Phys. Rev. D 100, 126010](https://doi.org/10.1103/PhysRevD.100.126010) (2019). [PDF](https://arxiv.org/pdf/1909.02001v1). See §§2.1 and 4.1–4.3, especially pp. 15–17, Eqs. (4.10)–(4.11), for the comparison over enclosures. See §§5.1–5.3, pp. 18–23, for the Unruh example and early infall, and Appendix A, pp. 36–42, for the ray and expansion estimates.
3. A. Ashtekar and B. Krishnan, [Dynamical Horizons and their Properties](https://arxiv.org/abs/gr-qc/0308033), Appendix A.1, Eqs. (A1)–(A4). The radial ingoing normal in our note is half their normal, so the cross normalization is $-1$.
4. C. Weedbrook et al., [Gaussian Quantum Information](https://arxiv.org/abs/1110.3234), §II on thermal states, passive mixing and the entropy of Gaussian states, especially Eqs. (46)–(49). The occupation variable here is $(\nu-1)/2$ in their symplectic convention.
5. A. Müller-Hermes and D. Reeb, [Monotonicity of the Quantum Relative Entropy Under Positive Maps](https://arxiv.org/abs/1512.06117), Theorem 1. The note needs only separate quantum channels on regulated field groups.
6. R. Bousso et al., [A Quantum Focussing Conjecture](https://arxiv.org/abs/1506.02669). Focusing is a possible justification of the lightsheet sign in the general setup. The finite model checks that sign directly.

### Two formula checks

**Entropy sign.** On p. 21 of [2], Eq. (5.9) displays the field contribution relative to the area with a positive logarithm on the right. The preceding prose calls it a reduction. Equation (5.3) and the positive gap defined in (5.4) fix the signed convention. With $D>0$ the missing entropy, use $S_{\rm gen}[L]=A_Q/(4G\hbar)-D$ up to the stated uncertainties. Equation (9) of [1] also gives a positive gap. Treat the unsigned scaling in (5.9) only as an order of magnitude.

**Arrival times.** On p. 42 of [2], Eq. (A.35) is not the difference of advanced times at a fixed exterior radius. Equation (A.4) gives $dv=2dr_*$ along an outgoing ray. Since ingoing rays have constant $v$, their separation in Killing time at fixed observing radius is $2[r_*(r_{\rm end})-r_*(r_i)]$. Inside the horizon $r_*(r_i)<0$ near $R$ and $r_*(0)=0$. The order of the endpoints and the factor two matter for this observable. The logarithmic order in (A.34) and (5.5) survives. No numerical coefficient for the QPI gap is inferred from this check.

**Terminal cut.** The additional consistency check in [methods.md](methods.md) compares p. 20 of [2] with the Schwarzschild curvature scale. This is our diagnostic under a frozen-interior assumption. It leaves the physical endpoint unresolved.

### Local PDF fingerprints

~~~text
1908.02755v2  SHA256  D03EBC53282D205FE5026608A64189B67F09290237D55A88C573A6AE38F59EF7
1909.02001v1  SHA256  2D4A7CDB7A36007ABE3DFAC5BE86F93F0EF3AD9CA6897D79147BF8695DCD2082
~~~

For review or publication the self-contained project files are note.pdf, note.tex, README.md, methods.md, reproduce.py, sensitivity.py and results/. References are linked above. The downloaded papers, working files in checks/, and coordination notes are outside that release set.
