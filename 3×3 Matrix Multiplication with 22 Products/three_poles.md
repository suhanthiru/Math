# Three nonintegral rank-one tensors with integral sum

**Proposition.** Let $R=\mathbb Z_2$ be the ring of 2-adic integers, $K=\mathbb Q_2$, $k=\mathbb F_2$, and $A,B,C$ finite free $R$-modules. Put $L=A\otimes_R B\otimes_R C$. Let $T_0,T_1,T_2$ be nonzero pure tensors in $K\otimes_R L$, each outside $L$. If $T=T_0+T_1+T_2$ lies in $L$, then
$$
\operatorname{rank}_k(\bar T)\le 5.
$$
This bound is sharp even for triples with rational coefficients. No bound on pole depths or lifting hypothesis is needed.

Write $T_i=\lambda_i P_i$ with $P_i=a_i\otimes b_i\otimes c_i$ and all factors primitive over $R$ (nonzero after reduction). This is obtained by extracting a power of 2 from each factor. Thus $v_2(\lambda_i)<0$ is the minimum valuation of the **entries of the tensor** $T_i$. We may change primitive representatives by units, adjusting $\lambda_i$. In the proof juxtaposition of vectors denotes tensor product in the order $A,B,C$.

## 1. Distinct reductions force a common line

Suppose the three $\bar P_i$ are not all equal. They must lie on one ruling line of the Segre variety. More explicitly, up to permuting modes, all three have common second and third factors over $k$.

* If all three are distinct, multiply $T$ by a power of 2 that clears the largest pole and reduce. The result is a nontrivial dependence among the $\bar P_i$. No two are dependent over $k$, so one is the sum of the others. A sum of two distinct nonzero pure tensors can be pure only if they agree in two factors. Indeed, if they differ in two factors, flattening at one of these factors has independent vectors on both sides and gives matrix rank two. This proves the assertion in this case.
* Suppose $\bar P_0=\bar P_1\ne\bar P_2$. The element
  $$
  U=(\lambda_0 P_0+\lambda_1 P_1)/\lambda_2
    = T/\lambda_2-P_2
  $$
  belongs to $L$ with reduction $-\bar P_2$. Take $a,b,c$ to be the factors of $P_0$ and extend them to bases. Normalize $P_1$ to $(a+x)(b+y)(c+z)$, where $x,y,z$ belong to twice the respective complementary direct summands. If $P_1=P_0$, then $\bar U$ is proportional to $\bar P_0$, a contradiction. Otherwise let $m$ be the minimum valuation of the coordinates of $(x,y,z)$. Then $D=(P_1-P_0)/2^m$ is integral. Its reduction is nonzero and consists only of terms with exactly one complementary factor, since $m\ge 1$. The reductions of $P_0,D$ are independent. Hence every integral vector in their $K$-span has coefficients in $R$ in this basis, by inverting a two-row minor with unit determinant. In particular $\bar P_2$ has no component with two or three complementary factors. A nonzero pure tensor with this property has at most one factor outside the corresponding base line. Indeed the component using the complementary projections of every factor outside its base line and the base factors in all other positions is nonzero. This proves the assertion also for a repeated point.

In the common-line situation, relabel so $\bar a_1,\bar a_2$ are independent. Write $b=b_0$, $c=c_0$. Choose integral linear forms taking $b,c$ to 1, respectively, and scale all $b_i,c_i$ to have value 1 under these forms. Thus $b_i=b+y_i$ and $c_i=c+z_i$ with $y_i,z_i$ in twice the corresponding kernels, and $y_0=z_0=0$. Contraction in both of these modes shows $u=\sum_i\lambda_i a_i$ is integral. Expanding gives
$$
T=u b c+\sum_{i=1}^2 a_i\big((\lambda_i y_i)c+b(\lambda_i z_i)+(\lambda_i y_i)z_i\big).
$$
Contracting first with the distinguished form on $C$ and subtracting $ub$ gives $\sum_{i=1}^2 a_i(\lambda_i y_i)$ integral. Since $a_1,a_2$ extend to an $R$-basis, both $\lambda_i y_i$ are integral. The same holds for both $\lambda_i z_i$. The terms with both $y_i,z_i$ vanish modulo 2, leaving at most five pure terms. The parentheses here denote tensors in the last two modes.

## 2. All three reductions coincide

Adapt bases to $P_0=abc$ and write $A=Ra\oplus A'$, $B=Rb\oplus B'$, $C=Rc\oplus C'$. Put $V=A'\oplus B'\oplus C'$. For $r=(x,y,z)\in V$ write
$$
\begin{aligned}
F(r)&=(a+x)(b+y)(c+z)-abc=L_1(r)+Q(r)+H(r),\\
L_1(r)&=x b c+a y c+a b z,\\
Q(r)&=x y c+x b z+a y z,\qquad H(r)=x y z .
\end{aligned}
$$
These pieces live in separate direct summands graded by the number of complementary factors. After unit normalization of the other two pure tensors we have
$$
T=sabc+\lambda F(u)+\mu F(v),\qquad u,v\in 2V.
$$
The base coordinate shows $s\in R$. The components with one complementary factor show $\lambda u+\mu v\in V$. If both differences are zero we are done.

Swap $u,v$ and their coefficients if necessary so that a nonzero coordinate $u_j$ has minimal valuation among all the coordinates of both. Put $d=v_j/u_j\in R$ and $w=v-du\in 2V$. Since $w_j=0$, the $j$th linear coordinate gives $(\lambda+\mu d)u_j\in R$. By minimality this implies $(\lambda+\mu d)u\in V$, and subtraction gives $\mu w\in V$.

Now expand
$$
\lambda F(u)+\mu F(v)=
(\lambda+\mu d)F(u)+\mu\big(F(du+w)-F(du)\big)
+\mu\big(F(du)-d F(u)\big).
$$
The first two terms are integral and have only linear parts modulo 2. In the first term every nonlinear monomial contains a factor of $(\lambda+\mu d)u$ and at least one further even coordinate. In the second every nonlinear difference contains a factor of $\mu w$ and at least one further even coordinate of $du$ or $w$.

The last term must therefore be integral. It equals
$$
\eta Q(u)+\eta(d+1)H(u),\qquad \eta=\mu d(d-1).
$$
In particular each of the three pair components of $\eta Q(u)$ is integral by the direct-sum grading. Multiplying one such pair by the remaining even vector shows $\eta(d+1)H(u)$ reduces to zero.

Consequently $\bar T$ is a tensor of the form $Xbc+aYc+abZ$ over $k$ (absorb the base term into $X$) plus surviving pair components. In this paragraph all symbols denote vectors over $k$. For each nonzero block of $u$ take its primitive part over $R$ and reduce, denoting the three possible results by $p,q,r$. Each surviving pair component is one of $pqc,pbr,aqr$, since a surviving scalar unit reduces to 1. A zero block contributes no pairs involving it. Up to two surviving pairs give the bound immediately. For all three use the identity
$$
Xbc+aYc+abZ+pqc+pbr+aqr
= Xbc+aYc+ab(Z-r)+pq(c-r)+(p+a)(q+b)r.
$$
This proves the proposition.

## 3. Sharpness and implications for multiplication

Let $e_0,e_1,e_2$ be basis vectors and $P(t)=(e_0+t e_1+t^2e_2)^{\otimes 3}$. The rational tensor
$$
S=(P(4)-2P(2)+P(0))/8
$$
has summands of valuations $-3,-2,-3$. The weights kill degrees zero and one, give 1 in degree two and give even integers in degrees three through six. Thus $S$ is integral and $\bar S_{ijk}=[i+j+k=2]$ over $k$. Its three first-mode matrix slices $M_0,M_1,M_2$ satisfy
$$
M_0+dM_1+eM_2=
\begin{pmatrix}e&d&1\\d&1&0\\1&0&0\end{pmatrix}
$$
of rank three for all $d,e$. In any pure decomposition the restrictions of the first factors to coordinates 1 and 2 span $k^2$, by independence of $M_1,M_2$. Choose two independent restrictions. One can solve for $d,e$ so that contraction by $(1,d,e)$ annihilates both selected factors. The resulting matrix still has rank three, requiring at least three further summands. Hence the binary rank is exactly five.

Assuming the [binary rank-23 theorem](https://arxiv.org/abs/2612.19539) for $3\times3$ multiplication, a rational or $\mathbb Q_2$ identity with exactly three nonintegral summands must have at least 18 further summands of valuation zero. Indeed the three poles have integral sum, each valuation-zero summand reduces to rank one, and positive-valuation terms vanish. Thus length at most 20 is impossible for this pattern. At length 21 the polar sum must reduce to rank five, and at length 22 it must reduce to rank at least four. This leaves length 22 open, and the argument gives no corresponding obstruction over $\mathbb C$.

## 4. At length 21, some pole must have depth at least three

Use the [binary point quotient bounds](https://arxiv.org/html/2610.11823v3#S3) in addition to the binary rank theorem. In a length-23 binary decomposition, no factor can occur in three terms in one mode. Killing that point would leave at most 20 terms for a quotient of rank 21.

Suppose exactly three summands of a length-21 decomposition over $\mathbb Q$ or $\mathbb Q_2$ are nonintegral at 2. The three together must reduce to rank five. Every displayed expansion into five terms must therefore be minimal and, with the 18 ordinary reductions, give a length-23 decomposition.

* In the common-line case, the five-term expression contains $b$ three times in the second mode, contradicting the point bound.
* If at most one quadratic block survives in Section 2, the rank is at most four. If exactly two survive, use the five-term expression as a linear part plus two quadratic blocks. The linear part already has each base vector twice in its corresponding mode. Each quadratic block repeats one base vector a third time. Again the point bound fails.
* Therefore all three leading points coincide and all three quadratic blocks survive. Since $d(d-1)\in 2R$ and each block of $u$ is even, a nonzero reduction of $\mu d(d-1)Q(u)$ requires $v_2(\mu)\le-3$. Thus at least one pole has depth at least three, and lowest-layer cancellation requires at least two poles of that maximal depth.

In this last case the polarized expression contains a tangent block $Xbc+aYc+ab(Z-r)$ and two more terms. The tangent block has rank three by minimality. The catalogue restriction of Section 3 of the main note applies to the 20 terms outside this block, with the same limit of 16 matching products. These observations leave open the length-21 case with deeper poles and the length-22 case with three poles.
