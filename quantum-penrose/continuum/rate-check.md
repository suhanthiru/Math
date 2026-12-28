# Scattering phase in a finite entropy calculation

This numerical experiment compares Hartle–Hawking and Unruh free scalar field states on a fixed Schwarzschild background. It uses the s-wave alone and near-horizon limiting radial factors in a finite basis of translated fourth-order B-splines. The observable is an entropy difference per unit dimensionless length.

With dimensionless frequency $k=R\omega$, occupation $n=1/(e^{4\pi k}-1)$ and s-wave transmission probability $\Gamma_0$, the reference is the integral of $[g(n)-g((1-\Gamma_0)n)]/\pi$ over positive frequencies, where $g(x)=(1+x)\log(1+x)-x\log x$. The script estimates this integral as 0.0073789619 using midpoint frequencies up to 3.5. The printed digits describe this discretization.

| Cells | Full phase | Cross term removed | Translation phase set to one |
|---:|---:|---:|---:|
| 24 | 0.00560024 | 0.00559582 | 0.00975225 |
| 96 | 0.00689255 | 0.00689134 | 0.01524754 |
| 384 | 0.00725376 | 0.00725345 | 0.01715812 |

At 384 cells, keeping the translation phase and dropping the cross term gave similar results. Keeping the cross term while erasing the phase more than doubled the reference value. Doubling the frequency grid from 4096 to 8192 changed the 96-cell full-phase result by less than 3 × 10⁻¹³. This controls one numerical choice only.

Run [rate_check.py](rate_check.py) with Python, NumPy and SciPy using the command below.

    python -B rate_check.py --check

These finite calculations do not prove a limiting rate or determine absolute generalized entropy. They do not include gravitational backreaction or establish the quantum Penrose inequality.
