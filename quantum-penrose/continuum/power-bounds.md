# A scalar rate crosses the stationary benchmark between two and three time units

For one real massless scalar on fixed Schwarzschild geometry, take independent incident data, a thermal up mode and stationary scattering. The objective adds the incident energy charge once to the horizon entropy loss per unit logarithmic time.

For frequency $k>0$, write $a=2\pi k$, $n=1/(e^a-1)$ and let $\gamma$ be the transmission probability. For incident occupation $u$, the outgoing occupation is $y=(1-\gamma)n+\gamma u$. The model minimizes

$$g(n)-g(y)+au,\qquad g(x)=(1+x)\log(1+x)-x\log x.$$

Since $g'(y)=\log(1+1/y)$ decreases, the minimizing $y$ is the larger of $(1-\gamma)n$ and $1/(e^{a/\gamma}-1)$, with the continuous limit at zero transmission. Sum the minima over real spherical harmonics and integrate against $dk/(2\pi)$ to obtain $p_{\rm opt}$.

## Numerical replay

Run from this directory with standard Python and assertions enabled.

    python -B power_bracket.py --check --bins 4096

Using the scattering and tail bounds implemented in the scripts, the replay gives $0.00764334\le p_{\rm opt}\le0.00855868$. Even twice the upper bound is only 0.01711736, while three times the lower bound is 0.02293002. Thus the stationary benchmark $1/45$ falls strictly between two and three times the rate.

This checks the arithmetic conditional on the scattering estimates. Applying the comparison to an evolving black hole still requires a mass response, a matching duration and the full reference entropy coefficient. The calculation assigns no entropy to the singular endpoint and leaves the quantum Penrose inequality open.
