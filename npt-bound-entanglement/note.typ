#set page(paper:"a4",margin:(x:54pt,top:63pt,bottom:60pt))
#set text(font:"Libertinus Serif",size:12.5pt,fill:rgb("#152d3e"))
#set par(leading:.70em,justify:true)
#set block(spacing:9pt)
#let ket(a) = $| #a ⟩$
#let bra(a) = $⟨ #a |$
#let tensor = $⊗$
#let succeq = $≽$
#let preceq = $≼$
#let succ = $≻$
#let teal=rgb("#106264")
#show link: it=>text(fill:teal,it)
#let title(body)=block(below:14pt,text(size:24pt,weight:"bold",body))
#let h(body)=block(above:14pt,below:6pt,text(fill:teal,size:14pt,weight:"bold",body))
#let call(body)=block(width:100%,fill:rgb("#edf6f5"),stroke:(left:2pt+teal),inset:11pt,body)
#let repo="https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/"
#title[Four-copy undistillability of qutrit Werner states and a class of endpoint witnesses]
#call[*Four copies.* In the convention $rho(3,alpha)=(I+alpha F)/(9+3alpha)$, the state is four-copy undistillable for
$ -0.4979122768 <= alpha <= 1. $
*Any copy count, restricted witnesses.* At $alpha=-1/2$ a rank-two test cannot be negative if its range or co-range contains a nonzero vector that factors into disjoint pairs and single sites. Each pair can have arbitrary Schmidt coefficients.]

The four-copy result improves the stated lower endpoint of #link("https://hexagonmath.org/pdf/2611.00464v1")[Tomar’s Theorem 1.4] by $0.0000122768$, closing about $0.585%$ of the gap to $-1/2$. It uses a signed combination of two of his certificates. The second result uses a separate polynomial calculation. The unrestricted four-copy question at $-1/2$ remains open here.

#h[1.  The rank-two test]
Let $F$ be the swap, $t=-alpha$, $Omega=sum_(i=0)^2 ket(i i)$, $Phi=ket(Omega)bra(Omega)$ and $M_k (t)=(I-t Phi)^(tensor k)$. Partial transpose replaces $F$ by $Phi$, so the state is NPT for $alpha < -1/3$. Group all of Alice’s factors and all of Bob’s factors. The vector $sum_(i,j) C_(i j) ket(i) ket(j)$ has Schmidt rank equal to the rank of $C$. By the #link("https://arxiv.org/abs/2310.05726")[partial-trace criterion], distillability from $k$ copies holds exactly when some complex matrix of rank at most two satisfies
$ q_k (t,C) = ⟨ "vec" C, M_k (t) "vec" C ⟩
= sum_(J ⊆ [k]) (-t)^(abs(J)) norm("Tr"_J C)_F^2 < 0. $

#h[Benchmarks and monotonicity]
One copy has threshold $-1/2$ since $abs("Tr" C)^2 <= 2 norm(C)_F^2$. For every $k>=1$ the operator $C="diag"(1,1,0) tensor (ket(0)bra(1))^(tensor (k-1))$ gives $2-4t$, strictly negative if $alpha < -1/2$. At $t=1/2$ we replayed Tomar’s three-copy qutrit certificate. All 4,675 orbit residuals vanished and all 715 multipliers were positive semidefinite (PSD). This reproduces the sharp threshold for three copies and, by padding with a traceless matrix unit, two copies.

Nonnegativity on all such matrices descends from $t>0$ to $0<=t'<=t$. Expand each factor at $t'$ as a convex combination of its value at $t$ and $I$. Identity slots give sums over row and column slices preserving the rank bound. For $t<0$ positivity is immediate.

#h[How the results fit together]
A negative four-copy witness in the remaining interval would have to avoid every product of two pair vectors in both support planes. This includes all three possible pairings of the four sites.

#pagebreak()
#title[2.  Combining two four-copy certificates]
Let $s=4979/10000$ and $a=2489/5000$. For $norm(C)_F^2=1/2$, the four-replica identities of #link("https://doi.org/10.5281/zenodo.25668346")[Tomar, §§3 and 8] give, at $r=s,a$,
$ q_4 (r,C)=nu_r + sum_(b=1)^4893 "Tr"(Z_(b,r) H_b (C)) + e_r(C),
  quad H_b (C) succeq 0, quad abs(e_r(C))<=epsilon_r . $
The two files use identical compressions $H_b$. We reconstructed the local indices, equality operators and all 29,987 residual orbit sums for each file. The table shows rounded values. The exact fractions are in #raw("four.json") and #raw("neighbor.json").

#align(center,table(columns:(1fr,1.6fr,1.6fr),inset:7pt,align:center,stroke:(x,y)=>(bottom:.45pt+rgb("#b1cacc")),fill:(_,y)=>if y==0 {rgb("#edf6f5")},
  [$r$],[$nu_r$],[$epsilon_r$],
  [0.4979],[$1.14808159 dot 10^(-5)$],[$1.859488 dot 10^(-12)$],
  [0.4978],[$4.60827811 dot 10^(-5)$],[$2.792361 dot 10^(-13)$]))
The first row alone reproduces the published bound. Retaining its positive margin and comparing eigenvalues as below gives $t=0.49791143285$.

#h[Why subtraction works]
For $gamma=100000/7866333$, the additional calculation is
$ Z_(b,s)-gamma Z_(b,a) succeq 0 quad (1<=b<=4893). $
We checked the common bases and all 4,893 characteristic polynomials after clearing denominators. This justifies subtracting the identities. Subtracting two scalar lower bounds would be invalid. Rescaling to unit Frobenius norm now gives
$ q_4 (s,C)-gamma q_4 (a,C)>=mu
=2[nu_s-epsilon_s-gamma(nu_a+epsilon_a)]. $
The factor two is essential. Here $mu approx 2.17899822815 dot 10^(-5)$.

#h[Five scalar comparisons]
Set $t=311195173/625000000$, $lambda=t/(s-gamma a)$ and $f_j (r)=(1-3r)^j$. On sectors with $j$ factors parallel to $Omega$, $M_4 (r)$ has eigenvalue $f_j (r)$. The five differences
$ f_j (t)-1-lambda (f_j (s)-1-gamma(f_j (a)-1)) $
vanish for $j=0,1$ and are strictly positive for $j=2,3,4$. Thus
$ q_4 (t,C)>=1-lambda(1-gamma-mu)>1.56 dot 10^(-11). $
The same exact checks give a zero lower bound at $t_*=(s-gamma a)/(1-gamma-mu) approx 0.497912276807786$. See #raw("combined.json"). This is below the numerical relaxation threshold of about $0.49793$ estimated in Tomar’s paper.
#pagebreak()
#title[3.  Endpoint tests on products of pairs]
Suppose a support plane contains a nonzero $p$ factoring over a partition into singles and pairs. We allow any second direction $u$ and any co-range. Taking $C^*$ interchanges the roles of the two supports.

#h[Eliminating the reference direction]
Put $M=M_k (1/2)$, let $Gamma$ denote row partial transpose and set $P=M^Gamma=(I-F/2)^(tensor k) succ 0$. Define
$ V=p tensor I, quad D=V^* M V, quad R=M V D^(-1) V^* M. $
Since $P$ has least eigenvalue $2^(-k)$, testing it on products gives $D succeq 2^(-k) norm(p)^2 I$. Minimizing the test on $p tensor z + u tensor w$ over $z$ leaves the expectation of $M-R$ on $u tensor w$. This is the Schur-complement argument of #link("https://arxiv.org/abs/2608.02647")[Wu and Zou, §7], developed for two-site references by #link(repo+"single-excitation-range/README.md")[Mishra and Senthilkumar, Proposition 10].

#call[*Tensor criterion.* It suffices to find a Hermitian $K$ with
$ -P preceq K preceq P, quad K^Gamma succeq R . $
Indeed $M-R=(P-K)^Gamma + (K^Gamma-R)$ is nonnegative on products. For tensor products of references, $P,M,R$ factor. Each $P^(-1/2) K P^(-1/2)$ is a Hermitian contraction, and $K^Gamma succeq R succeq 0$ preserves order on tensoring. Thus the criterion composes over blocks.]

#h[The correction on a pair]
By local unitary invariance and scaling, write $p=ket(00)+x ket(11)+y ket(22)$ with $0<=y<=x<=1$. Retain just levels 0 and 1 at both sites on both sides. On this smaller space form $M_0,R_0$ with reference $p_0=ket(00)+x ket(11)$. If $J$ is the inclusion, take
$ K=R^Gamma + 1/4 [J(M_0-R_0)J^*]^Gamma . $
Each two-level factor of $M_0$ is PSD, hence $M_0-R_0 succeq 0$ by the Schur complement. This proves $K^Gamma succeq R$. The polynomial inequalities on page 4 prove the remaining bounds.

For a single site choose $K=R^Gamma$. At $p=ket(0)$, the blocks of $P-K$ and $P+K$ on $ket(00)$ are 0 and 1. On $(ket(0j),ket(j 0))$ for $j=1,2$ they are $"diag"(0,1)$ and $mat(2,-1;-1,1)$ respectively. On the product of the two orthogonal complements they are $I-F$ and $I$. All are PSD. This completes the proof. Slicing as on page 1 also permits independent $0<=t_i<=1/2$. A slice of $p$ remains a product of singles and pairs or vanishes, leaving a rank-one test at most.

#h[An open neighborhood for four sites]
Let $y_i$ denote each pair’s smallest divided by largest Schmidt coefficient. If either plane contains a unit vector within Euclidean distance $min(y_1^2,y_2^2)/2176$ of the unit product of two full-rank pairs, its endpoint test is also nonnegative. The stronger polynomial checks and proof are in #raw("gap.py") and #raw("neighborhood.md").

#pagebreak()
#title[4.  Verification and scope]
#h[Polynomial signs throughout the Schmidt chamber]
After clearing positive denominators, each of $P-K$ and $P+K$ splits into 19 components, the largest of size 15. We use symmetric elimination. At a positive pivot $h$, multiply the Schur complement by $h$ and divide out only factors proved positive. A residual zero matrix is checked entry by entry.

For $0<y<x<1$, extract common monomials, then use the substitution $x^r=u/(1+u)$, $y^r=x^r v/(1+v)$ with $r=1$ or $2$ according to exponent parity. Nonnegative coefficients of each cleared nonzero pivot prove strict positivity for $u,v>0$. The verified ranks are 72 and 81 respectively. The audit independently builds the two-level operator and checks the pivots by fraction-free determinants. Continuity covers degeneracies since $D$ stays invertible.

The correction is essential for the tensor argument. For $p=(ket(00)+ket(11))/sqrt(2)$ the uncorrected $R^Gamma$ has generalized eigenvalue $-11/9$ relative to $P$ #link(repo+"support-and-projector-notes/NOTES.md")[(Mishra and Senthilkumar, §5)]. Its square $121/81$ exceeds one, so tensoring two uncorrected operators fails the upper matrix bound. The corrected result still applies to this product and any other direction.

#h[Arithmetic behind the four-copy margin]
In the four-replica model take $C=A B^* / 2$ with $A$ an isometry onto a plane containing its range, $B=2C^* A$, and $norm(C)_F^2=1/2$. Then the vectorizations of $A/sqrt(2)$ and $B/sqrt(2)$ are unit vectors. Swapping the auxiliary qubits and the sites $J$ between them gives $norm("Tr"_J C)_F^2$. This fixes the scale of the objective.

With $S_r$ the sum of absolute residual orbit sums, Tomar’s Lemma 3.6 gives
$ epsilon_r=162^4 (131/1440)^4 (31/180) S_r . $
The verifier reconstructs integer orbit numerators by coprime moduli whose product exceeds twice a triangle bound. All modular products stay within the exact integer range of their representation. Final signs and spectral comparisons use exact arithmetic. See #raw("verification.md") for the bounds and #raw("replay.py") for the checks.

#h[What remains open here]
#link("https://arxiv.org/abs/2611.34921v2")[Faisal’s revised preprint] reports NPT bound entanglement in every local dimension $d>=3$, at other parameters. The #link("https://www.mefyi.com/papers/werner-endpoint-inequality/")[companion paper by Tomar] and the #link(repo+"four-replica-notes/FOUR_COPY_THEOREMS.md")[Hermitian four-copy results] cover other structured tests. This note does not resolve $-1/2<=alpha < -t_*$ for unrestricted four-copy qutrit witnesses.


