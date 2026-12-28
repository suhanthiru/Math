# A limit of optimizing the two-dyad comparison

The inequality (3) in [dyad-shapes.md](dyad-shapes.md) bounds the absolute cross term. Its sufficient test (4) misses some genuine zeros for **every** decomposition, even with both positive matrices optimized. Here is a uniform example near which the same obstruction persists.

Take the first qutrit plane $W=\operatorname{span}\{|0\rangle,|1\rangle\}$ and the two unit vectors on the other three qutrits
$$
 s=|000\rangle,\qquad t=(|111\rangle+|122\rangle)/\sqrt2.
$$
Let $C=P_W\otimes st^*$. It has rank two and $q_4(C)=0$, since the one-site factor has zero value. Write $Xx=x\otimes s,\ Yy=y\otimes t$ for $x,y\in W$. For any decomposition of $C=XY^*$ as the sum of two rank-one terms the normalized directions can be taken to be
$$
 D=(Xx)(Yy)^*,\qquad E=(X y^\perp)(Y x^\perp)^*
$$
where $x,y$ are unit vectors with $c=|\langle x,y\rangle|>0$. Indeed, after identifying the planes by $X,Y$, the sum is the two-dimensional identity. Subtracting a scalar multiple of $xy^*$ leaves rank one precisely for the coefficient $1/\langle y,x\rangle$. The remaining image is orthogonal to $y$, and its kernel contains $x$. The normalized ratio of the two sides of (4) is unchanged under independent nonzero rescalings of the terms.

For $u=Xx,\ v=Yy$ the one-site formula and products give
$$
 \begin{split}
 q(P_u)&=1/16,\qquad q(P_v)=3/16,\qquad
 b(P_u,P_v)=(1/2-c^2)/8,\\
 q_D&=1-c^2/2,\qquad b(D,D^*)=b(P_u,D)=b(P_v,D)=0 .
 \end{split}
$$
For example, the two-qutrit entangled factor in $t$ has one-copy reductions of purity $1/2$, so its projector has two-copy value $1-1/2+1/4=3/4$. In each vanishing pairing one register pairs $|0\rangle\langle1|$ with its reverse or with a diagonal term. Also all three physical one-site supports of $s$ are orthogonal to the corresponding supports of $t$. The same five values apply to $E$, since $|\langle y^\perp,x^\perp\rangle|=c$.

In the basis $[u,v]$, the matrix $R$ of (2) has diagonal $a,b>0$ and upper off-diagonal $z$ with $ab=1+|z|^2$. Consequently
$$
 q([u,v]R[u,v]^*)=a^2/16+3 b^2/16+2ab(1/2-c^2)/8+2|z|^2 q_D .
$$
This is minimized at $z=0,\ a/b=\sqrt3$, with value
$2(\sqrt3/16+(1/2-c^2)/8)\ge(\sqrt3-1)/8>0$. The normalized right side of (3), dividing by $\sqrt{q_D q_E}$, is therefore
$$
         1+\frac{\sqrt3/16+(1/2-c^2)/8}{1-c^2/2}
         \ \ge\ 1+(\sqrt3-1)/16 .
$$
The other elementary test by crossed Cauchy–Schwarz on $P_4$ has normalized bound $1/(1-c^2/2)>1$, tending to one as $c\to0$. Thus neither sufficient comparison works on any finite decomposition at this example.

For (4) there is a uniform obstruction even on a neighborhood in the rank-two locus. Locally factor $C'=X'Y'^*$ with both maps continuous at $X,Y$, for example by taking $X'=C'Y,\ Y'^*=(X'^*X')^{-1}X'^* C'$. The direction parametrization still applies before normalizing the images of $X',Y'$. The optimized ratio is continuous by (7), uniformly over the two unit spheres, including $c=0$. At the limit $c=0$ the image vectors defining each term still lie in disjoint planes. Compactness and the strict uniform gap give the claim. The example therefore prevents a proof of the endpoint using only a search for a successful decomposition under (4).
