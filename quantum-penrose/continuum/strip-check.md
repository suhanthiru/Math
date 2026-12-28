# Mutual information across a gap in the scalar vacuum

How strongly do two regions share information as the gap between them shrinks? This calculation studies two parallel half-spaces for a free real scalar field in flat space. It supplies a reference scale for entropy calculations near a horizon. The gravitational geometry and its response to the field lie outside this test.

Let $j(l)$ be the mutual information between half-lines separated by distance $l$ in the two-dimensional vacuum of a mass-one scalar. The calculation estimates

$$
\kappa=\int_0^\infty l j(l)\,dl.
$$

Integrating over transverse momenta in four spacetime dimensions gives a coefficient $\kappa/(2\pi)$ per unit area at unit separation for a massless scalar. Here the convention uses the full mutual information.

## Numerical comparison

Run `python -B strip_check.py --check --full` with NumPy and SciPy. The [script](strip_check.py) computes the log determinant from squared singular values. At the common integration cutoff of 7, the rapidity and momentum calculations agreed to within $6\times10^{-15}$ at five separations from 0.001 to 4. The complete integral below uses the rapidity calculation.

| Rapidity step | Cutoff | Estimate of κ | First term |
| ---: | ---: | ---: | ---: |
| 0.280 | 7 | 0.03476703417 | 0.03124486502 |
| 0.200 | 9 | 0.03477793634 | 0.03124981154 |
| 0.155 | 10 | 0.03477833778 | 0.03124996510 |
| 0.120 | 11 | 0.03477841830 | 0.03124999355 |

The first term approaches the reference integral 1/32. The two finest estimates of κ differ by about 0.000000081. This supports **κ ≈ 0.03478**, or about 0.005535 after division by 2π. The tail estimates printed by the script exclude quadrature and rounding errors. The decimal value has no certified error interval. The calculation does not determine the absolute gravitational entropy required by the quantum Penrose inequality.
