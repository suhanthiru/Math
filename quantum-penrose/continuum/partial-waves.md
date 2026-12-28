# How much of the scalar entropy difference comes from the s-wave?

The lowest angular mode accounts for about **90.6%** of the entropy coefficient in an eight-mode calculation. The next mode contributes another 9.17%. The comparison uses one real massless scalar on a fixed Schwarzschild background and the Hartle–Hawking and Unruh occupation factors.

| Angular index | Energy coefficient | Entropy coefficient |
|---|---:|---:|
| 0 | 0.00673601447 | 0.00737896199 |
| 1 | 0.00072241656 | 0.00074720699 |
| 0 through 7 combined | 0.00747817806 | 0.00814628032 |

Use dimensionless frequency $k=R\omega$, transmission probability $\Gamma_\ell$, occupation $n=1/(e^{4\pi k}-1)$ and $g(z)=(1+z)\ln(1+z)-z\ln z$. The energy and entropy integrands, respectively, are

$$
4\pi k n\Gamma_\ell,\qquad g(n)-g((1-\Gamma_\ell)n).
$$

Multiply both by $(2\ell+1)/\pi$ and integrate from 0 to 3.2. Concavity of $g$ bounds the entropy integrand below by $n\Gamma_\ell g'(n)=4\pi k n\Gamma_\ell$ and above by $\Gamma_\ell g(n)$. The code checks these inequalities after quadrature for each mode.

## Reproduction

Run [log_check.py](log_check.py) with Python, NumPy and SciPy.

    python -B log_check.py --check

The code integrates the radial equation from dimensionless tortoise coordinate −32. Changing the outer matching coordinate from 180 to 360 while increasing the Gauss–Legendre order per panel from 18 to 30 changed the entropy sum by about 3.82 × 10⁻⁹. The largest flux conservation error at the finer setting was below 3.5 × 10⁻⁹.

These changes measure numerical sensitivity. They do not bound the omitted frequencies or angular modes. The calculation compares two states on the same geometry. It does not give an absolute entropy, incorporate backreaction or settle the quantum Penrose inequality.
