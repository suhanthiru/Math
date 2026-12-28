# How much entropy does the linear estimate miss?

For one real massless scalar on a fixed Schwarzschild background, the entropy loss rate $p_S$ exceeds its linear energy estimate $p_0$. Their separate intervals overlap. Bounding the difference at each frequency before integration gives a strictly positive interval.

Use $k=R\omega$ with Schwarzschild radius $R$. For each angular mode, integrate the two terms $g(n)-g((1-\gamma)n)$ and $a n\gamma$ respectively against $(2\ell+1)\,dk/\pi$ over positive frequencies and sum over all degrees. Here $\gamma$ is the scalar transmission probability. Both rates are per unit logarithmic affine time. The [radial transfer](rate_certificate.py) and [thermal bounds](rate_bracket.py) use this same convention.

$$
          \boxed{\displaystyle
       0.000617064\ \le\ p_S-p_0\ \le\ 0.000738852 .}           \tag{545.1}
$$
Run the following in the continuum directory with Python 3.12 and assertions enabled.

    python -B relative_rate_check.py --check --bins 8192 --sub 48

The [script](relative_rate_check.py) imports the two inspected transfer and thermal enclosures [rate_certificate.py](rate_certificate.py) and [rate_bracket.py](rate_bracket.py). It uses no floating-point spectrum and only the printed diagnostics use floats.

## 1. Monotonicity and remainders

Put $a=4\pi k$, $x=e^{-a}$, $n=x/(1-x)$, $g(u)=(1+u)\ln(1+u)-u\ln u$ and $\gamma=\Gamma_\ell(k)$. The single-channel integrand after removing the energy tangent is
$$
     g(n)-g((1-\gamma)n)-a n\gamma
          =\sum_{j=1}^\infty\frac{\gamma^{j+1}}{j(j+1)}
                           \sum_{i=1}^j x^i .
$$
To check the series, differentiate in $\gamma$. The derivative is $n\log((1-\gamma x)/(1-\gamma))$. Expand both logarithms and integrate from zero, taking the monotone limit at unit transmission.

All terms are increasing in $x,\gamma$ in the weak sense. The remainder after $J$ terms lies in $[0,n\gamma^{J+2}/(J+1)]$ by bounding the inner sum by $n$ and telescoping. The script uses $J=64$, and both signs of directed rounding in units of $10^{-22}$ at each positive operation. The exponentials and both bounds on $\pi$ are as in rate_bracket.py. On a first bin $(0,b)$ with $\gamma\le C k^2$, the entire sum is at most $n\gamma^2\le C^2 b^3/(4\pi)$.

## 2. Range and output

For degrees 0 and 1 the two-sided radial transfer bounds use 48 subdivisions in the grid parameter of rate_bracket.py and 8192 frequency bins per unit up to 2. The checks on the local transfer step and on the mean-potential rounding still run on this grid. For degrees 2 through 9 use 256 bins per unit with the forbidden-interval slope bound on transmission from above and the positive above-barrier estimate from below where applicable. At all degrees one can discard any missing lower contribution. For the upper contribution beyond these ranges add both tails of **the entire entropy** from rate_certificate.py, which dominate the nonnegative nonlinear part.

The degree-zero contribution in the run was enclosed between $0.0005983997$ and $0.0006823349$, and the degree-one contribution including multiplicity between $0.0000186115$ and $0.0000305971$. The two uncomputed tails were allowed less than $0.000013261$ together. The printed total lower and upper numerators in units of $10^{-9}$ were $617064$ and $738852$, with outward integer rounding after addition. The exact-command rerun includes an assertion for both integers.

This calculation concerns the scalar field on the fixed geometry. It gives no bound on the total gravitational entropy or the ADM mass. The quantum Penrose inequality remains open.
