# Five-replica equations have a kernel of dimension at least 2,326

28 December 2026. An exact rank certificate for the unrestricted four-copy qutrit Werner problem at $\alpha=-1/2$.

## Claim and role in the proof attempt

In the notation of [spin-derivatives.md](spin-derivatives.md) use the twirled real symmetric moment space on $\operatorname{Sym}^4 K\otimes K$, $K=(\mathbb C^3)^{\otimes4}\otimes Q,\ Q=\mathbb C^2$. Twirling includes averaging over permutations of the four physical sites. Use the five whole-slot transpose charts, and require the range removed by each chart projection $P_i$ to contain every spin ket below in the corresponding chart, including all changes of local bases.

**Theorem.** The equations on real symmetric invariant moments
$$
 P_i\Gamma_i(Y)P_i=0\ (0\le i\le4),\qquad
 E(Y)=(D_a(W)Y,D_b(W)Y,GY)=0
$$
have a common kernel of real dimension at least $1756+570=2326$. The three maps in $E$ are the full matrix maps in [five-replica-bound.md](five-replica-bound.md). Here $W=F_Q\prod_{i=1}^4(I-F_i/2)$.

This lower bound limits the rank to be proved in a numerical inverse test. For example, if the first chart is reduced to 27,564 coordinates exactly, the other charts and $E$ have joint rank at most 25,238 there. The theorem gives neither a lower bound on that rank nor positivity at the endpoint.

## 1. First derivatives

Use slots $0,\ldots,4$. The first four hold $a$ and the last holds $b$. For $k$ active physical sites take a vector $x$ on those qubits and $Q$ whose two columns have equal positive norm and are orthogonal. Put $\Theta x=J\bar x$, $J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)^{\otimes(k+1)}$. The other $r=4-k$ sites are qutrits with arbitrary spectator tensors $s,t$. Embed the active qubits in fixed local planes and use
$$
 a=x\otimes s,\qquad b=\Theta x\otimes t .
$$
Tensor factors are reordered to their original positions. The active contracted gradients vanish by the qubit swap identity of §4 of [spin-derivatives.md](spin-derivatives.md), which holds for every $k$. The spectator factors separate in $W$, so the full gradients also vanish. The gauge equation holds since the marginal of $a$ on $Q$ is scalar. Normalizations can be omitted by homogeneity.

Vary one ket by an arbitrary active tensor times a spectator tensor $v$. Use letter A for varying $a$, B for varying $b$. Differentiate $|a^4 b\rangle\langle a^4 b|$ with respect to a real parameter. Take the real twirl. In every chart at least one side of each first derivative is killed by $P_i$, hence these derivatives satisfy all five Gram equations. In A the derivative includes all four possible insertion slots. Each variation also includes the adjoint term.

Let $L$ be the space of derivatives from varying $b$ when $k=4$. The companion proof gives $\dim(L\cap\ker E)\ge1756$. Here we construct a matrix $J_0$ of columns in the span of derivatives with $k=1,2,3$, and tests $T$ vanishing on $L$. We prove
$$
             \operatorname{rank} EJ_0\le190,\qquad
             \operatorname{rank}\binom{E}{T}J_0\ge760 .                    \tag{1}
$$
Indeed the dimension of the image under $T$ of $\operatorname{im}J_0\cap\ker E$ is the difference of these ranks. This adds at least 570 independent directions modulo $L$.

## 2. Permutation coordinates

For a permutation $p$ let $U_p$ put the input at $p(j)$ in output position $j$, so $U_pU_q=U_{q\circ p}$. Coordinates are traces against tensor products of these words, one at each site including $Q$. They separate invariant matrices by Schur–Weyl duality. For an unsymmetrized real matrix the transpose contribution is obtained by inverting all permutations. Work with unnormalized sums over the active placements. Dropping a nonzero scalar common to the tests of one column does not affect ranks.

On a qubit, transposing slot 4 and conjugating it by the spin matrix gives the self-adjoint involution
$$
 {\cal R}(M)=\operatorname{Tr}_4(M)\otimes I-M.
$$
Write $f(p)=(p(4),4)\circ p$, interpreting a repeated transposition index as identity. On words the rule is
$$
             U_p\ \longmapsto\
             \begin{cases}
             U_p & p(4)=4,\\
             U_{f(p)}-U_p & p(4)\ne4 .
             \end{cases}                                               \tag{2}
$$
This follows by closing the slot-4 wire. Apply (2) on every active site and on $Q$. For B this moves the active unvaried ket to $x^5$ and the variation to the last bra. The resulting elementary evaluations, with a formal bilinear pairing, are
$$
          C(p)=(y^{\otimes4}\otimes z)^T U_p x^{\otimes5}.
$$
Here $y$ replaces $\bar x$, and $z$ is free. For A with the insertion at slot 3 the evaluation is $C(p^{-1}\circ\tau)$ with $\tau=(3,4)$ applied at every site, after interchanging the roles of $x,y$ in the parameterization. In fact the transformed A ket has its variation at slot 3, and transposition followed by moving that variation to slot 4 gives the indicated word. The $Q$ permutation can be set to identity by composing all permutations on the left by its inverse, since $x^5$ is symmetric. Average over the $k!$ physical orders. Conjugating the permutations simultaneously by those of slots $0,\ldots,3$ preserves this evaluation.

For $k=2,3$ use independent formal $x,y$ subject to $y^Tx$ scalar, in two-column notation. Every such evaluation lies in the complex span of the real derivatives once the indicated transpose term and insertion sums have been included. To see this, take a real functional vanishing on the real derivatives. Varying the complex phase of the inserted tensor allows both parts of its unsymmetrized contraction with the symmetrized test to be recovered. It must vanish as a polynomial on the real form. The real form is dense for these polynomial identities. With $D=2^k$, the full-rank $x$ locus is a smooth irreducible bundle of codimension three as in §3 of the companion proof. For rank-one $x$, the scalar must be zero and two independent equations are imposed on $y$, so this part has ambient codimension $D-1+2>3$. Rank-zero $x$ gives codimension $2D>3$. Every component of the three-equation variety has codimension at most three, so the full-rank locus is dense. The first two coordinate columns supply a smooth point of the real form and real analytic continuation applies. In the spectator factors, $s,\bar s,t,\bar t$ can likewise be treated as independent by ordinary polynomial polarization. Since the resulting integer columns are real, membership in the complexified span gives membership in the real span.

In jet_words5.py the $x$ samples have two identity pivot rows and entries in $\{0,\pm1\}$ elsewhere. The corresponding rows of $y$ are solved to make $y^Tx$ scalar. Use basis vectors for $z$. Integer contractions sum over the nonzero coordinates of $x^{\otimes5}$. The small modular selections keep 9 columns among 357 word orbits for $k=2$, and 171 among 12,664 orbits for $k=3$. Completeness of either selection is unnecessary. For $k=1$ use just B, take $x$ to be the identity frame and vary only the spectator of $b$. The active table is $2^{\#\mathrm{cycles}(p)}$ after making the $Q$ permutation identity. These derivatives are tangent to actual spin pairs and satisfy $E=0$.

## 3. Spectator words and columns

Before taking the transpose term the spectator factors are
$$
 \begin{array}{c|cc}
 &\text{ket}&\text{bra}\\\hline
 \mathrm B&s^4 v&s^4 t\\
 \mathrm A&s^3 v t&s^4 t .
 \end{array}
$$
First take orbits of tuples of permutations by permuting spectator sites, composing on the left by permutations of the repeated ket positions, and on the right by permutations of the repeated bra positions. To impose local dimension three, at each site and for each choice of four slots add the alternating sum of the 24 corresponding right compositions as a zero relation. These are the rows in jet_spectra5.py.

The rational nullspace of those rows is exactly the span of the spectator evaluations in orbit coordinates. Indeed the kernel of the single-site permutation representation in dimension three is the two-sided ideal generated by the four-slot alternator. By Schur–Weyl duality the missing irreducibles have more than three rows, precisely those whose restriction to four slots contains the sign representation by the branching rule. Allowing every four-slot subset and arbitrary left multipliers already spans the two-sided ideal, by conjugation. For a tensor product of sites the kernel is the sum of those one-site ideals tensored with the other word spaces. Averaging over the orbit symmetries commutes with passing to the quotient in characteristic zero. Every relation projects to a combination of the stated relations on orbit representatives, since the four-slot subsets are permuted among themselves. Finally independent ket and bra polarization spans the appropriate symmetric powers of the full spectator tensor space. Thus there are no further spectator relations. Taking the integer nullspace basis is legitimate.

Use all Cartesian products of the selected active columns and the spectator basis columns. The numbers are
$$
 \begin{array}{c|c|r|r|r}
 k&\text{letter}&\text{active}&\text{spectator}&\text{products}\\\hline
 1&B&1&381&381\\
 2&A&9&59&531\\
 2&B&9&23&207\\
 3&A&171&3&513\\
 3&B&171&2&342\\\hline
 &&&&1974
 \end{array}
$$
Sum over all choices of the active sites, the insertions and the transpose as above. These 1,974 columns need not be independent.

## 4. Upper bound on the equations

Drop the overall normalization in each output. Pair the Euler outputs with arbitrary local permutations on the four remaining slots, fixing 3 for $D_a$, or 4 for $D_b$ before the trace. For $G$ fix 3 at each physical site and allow the full permutation group on $Q$. This tests every component of the invariant outputs, including the nonsymmetric parts.

The trace with $XW$ places $W$ on the left of the testing operator, so each physical permutation $p$ is replaced by $2U_p-U_{p\circ\tau}$, and the $Q$ permutation by $U_{p\circ\tau}$. Here we use $16W$. For $G$ double the trace-free projection. Replace $U_p$ at $Q$ by zero if $p(3)=3$ and by
$$
                  2U_p-U_{(p(3),3)\circ p}
$$
otherwise. Since the relevant gradient or qubit constraint at the base pair vanishes, an insertion outside the contracted pair for the Euler outputs, or outside slot 3 for $G$, makes zero contribution. For $G$ only A remains. For $D_a$ only A and transposed B remain, and for $D_b$ only transposed A and B remain. The discarded Euler orientations have identically zero active tables, checked before the site shuffle in jet_maps5.py.

The first three unchanged $a$ slots can be permuted independently on the two sides, with a simultaneous action at all sites. Enumerating multisets of physical permutations and then taking these orbits leaves 11,902 tests for each Euler output and 59,094 for $G$. The product expansions above can be performed separately in the active and spectator words, then summed over all choices of the $k$ active sites.

To reduce the computation in jet_upper5.py, stack the two Euler output tables before reducing columns. For each $k$ and each mode the two retained active factors are exact negatives, checked entrywise. Thus one can use the active A table and the combined spectator table $[S_A,-S_B]$, with the appropriate orientation in each mode. Choose column bases of these two stacked factors separately. Their pair products, shuffled over active placements in each mode, span the Euler image. For $G$, if the two orientations have factors $A,a$ and $B,b$, use
$$
       A\otimes a+B\otimes b
       =\tfrac12\sum_{\epsilon=\pm1}(A+\epsilon B)\otimes(a+\epsilon b)
$$
columnwise and likewise reduce each factor. One factor of each negative-sign product has zero rank. The counts are
$$
 \begin{array}{c|cc|c|c}
 &k=2&k=3&\text{matrix size after shuffle}&\text{rank}\\\hline
 (D_a,D_b)&4\cdot17&41\cdot2&23804\times150&142\\
 G&2\cdot12&14\cdot2&59094\times52&48 .
 \end{array}
$$
For integer matrices $A$, independence of candidate pivots is established modulo 1,000,003 on $A^T A$ and the rank of the full Gram matrix is computed over the rationals. Its rank equals that of $A$ by real positivity. The final ranks are also exact Gram ranks. This proves the upper bound $142+48=190$.

## 5. Tests modulo the all-active space

Use two kinds of tests on all five slots.

1. Multiply a local permutation word on physical site 0 by the three-slot alternator on slots $0,1,4$. This vanishes for each placement using a qubit at that site, in particular on $L$.
2. Write $S$ for the swap of whole slots 3 and 4. For a product of five local words $U$ form $(I-S)U(I-S)$ and apply the **qubit word rule (2)** on every site, including $Q$. Use the resulting formal linear combination of words unchanged on the qutrit problem. On $L$ all sites are qubits, so (2) transfers to the moment. One side of every transformed derivative is fully symmetric in all five slots, and $I-S$ kills it.

Rule (2) uses the same coefficients for every placement, including on a spectator. In the expanded loop shifted_spec, a permutation fixing slot 4 contributes $2U_p-U_p=U_p$. A preliminary diagnostic used a factor 3 in that loop, which would change the testing functional with the placement. Its rank was discarded. The corrected replay uses the factor 2 throughout.

The script jet_lower5.py evaluates the equations and these tests directly on the product columns, summing over all site placements. For the new tests it includes both orientations and every possible insertion, with the alternating signs in the definitions above. For the second test the two copies of (2) on each active site cancel by involutivity. This shortcut is made only on qubits. The slot-3 insertion is moved by a transposition among slots $0,\ldots,3$, which commutes with the last-slot rule.

With 420 sampled rows per equation type the rank modulo 1,000,003 is 190. Adding the two kinds of tests gives rank 760 modulo the same prime. The second seed repeats these two ranks. The row choices only specify minors, so no probabilistic inference is needed. A nonzero modular minor is nonzero over the rationals. This proves the second inequality of (1) and the theorem.

## 6. Replay

In a fresh directory with Python 3.12, NumPy 2.5.4 and python-flint 0.9.0 run

    python -B -u verify_jets5.py

Keep assertions enabled. The program creates work/jets, recomputes the character sums, generates the tables, evaluates the full restrictions and runs both modular checks. The active sample seeds and the final test seeds are fixed. Only the displayed integer ranks matter, and column basis choices can depend on software versions. No large search files or floating-point eigenspaces are inputs.

The integer contractions use signed 64-bit arrays. In the active samples $x$ has absolute entries at most 1 and $y$ at most 32. The script bounds the absolute sum including the $k!$ orders by the number of nonzero input tuples times $32^4 k!$. Retained active and primitive spectator entries have absolute value at most 20,000. The spectator relation rows have absolute sum at most 24. The expansions (2) on active sites have at most $2^4$ terms and the spectator implementation uses absolute coefficient sum at most $3^3$. Even the product bound
$$
     20000^2\cdot 16\cdot27\cdot6\cdot 8\cdot 6\cdot 3^4 < 2^{62}
$$
covers those expansions together with the placement, orientation, insertion and word sums in the direct tests. For the upper rank computations igr checks the absolute bounds for integer dot products, separating low and high digits where needed and recombining over the integers. Modular ranks and arbitrary precision integer ranks use FLINT. Timings in the log serve only as diagnostics.
