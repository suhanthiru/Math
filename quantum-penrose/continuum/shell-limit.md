# Which angular modes survive a shrinking spherical shell?

Consider a conformally coupled massless scalar in four dimensions. As the reference radius $d$ shrinks, each fixed angular harmonic loses its angular contribution in the scaling below. Harmonics whose index grows like $1/\sqrt d$ retain it. The distinction matters when a calculation sums over all angular modes.

## Geometric assumptions

Use dimensionless radius $r=dz$, shifted advanced time $w$ in units of $d^2$, and lengths in units of $R d^{3/2}$ for the reference length $R$. Assume the rescaled spherical metric takes the form

$$
 B^2(m_2/z-d)\,dw^2+2B\,dw\,dz+(z^2/d)\,d\Omega^2.
$$

Here $d\Omega^2$ is the unit sphere metric. On compact patches of $z>1$ assume that the lapse factor $B$ tends to one and the mass parameter $m_2$ tends to a constant $y>0$, with convergence through two derivatives. This calculation takes these limits as hypotheses.

Set $s=z^2/(2y)$ and $Z=w+s$. Since $dz=(y/z)\,ds$, the limiting radial metric is $(y/z)(-ds^2+dZ^2)$. Divide the full metric by $z^2$ and transform the field by conformal covariance. The sphere now has radius $1/\sqrt d$ and the limiting radial metric has conformal factor

$$
 A(s)=y/z^3=1/(2^{3/2}\sqrt y\,s^{3/2}).
$$

## A finite angular contribution

For a spherical harmonic of degree $\ell$, suppose $d\ell(\ell+1)\to p$. The angular eigenvalue contributes $pA(s)$ to the limiting radial potential. The sphere scalar curvature $2d$ vanishes in the limit. The radial curvature satisfies $A\mathcal R=\partial_s^2\log A=3/(2s^2)$. Multiplication by the conformal coupling $1/6$ therefore gives

$$
 \left[\partial_s^2-\partial_Z^2+
 \frac{p}{2^{3/2}\sqrt y\,s^{3/2}}+\frac{1}{4s^2}\right]\psi=0.
$$

For example, take $d=1/N^2$ and $\ell=N$. The angular eigenvalue is $1+1/N$, whereas for fixed $\ell=1$ it is $2/N^2$. Even the number of harmonics through degree $N$ grows as $(N+1)^2$ when multiplicity is included.

This is a local limit of the wave equation coefficients. It gives no control of the quantum state, the summed entropy or the region inside the reference shell. The quantum Penrose inequality remains open.

Run `python -B shell_check.py` for exact checks of the coordinate substitution, curvature coefficient and angular examples.
