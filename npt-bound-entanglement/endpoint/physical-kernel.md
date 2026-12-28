# An extra direction in the five-replica kernel

28 December 2026. A rank bound for the unrestricted four-copy qutrit Werner endpoint $\alpha=-1/2$.

## Result

Use the five charts, their spin supports $Z_i$ and the invariant real symmetric moment space of [spin-supports.md](spin-supports.md). Write $\Gamma_i$ for the change to chart $i$, permuting whole slots and then transposing the capital letters. Let $P_i$ project onto the orthogonal complement of $Z_i$ in the equal-letter subspace. Use the right-product convention for the two Euler maps and the gauge in [five-replica-bound.md](five-replica-bound.md). Write $E=(D_a(W),D_b(W),G)$.

**Theorem.** The joint kernel of the equations
$$
    P_i\Gamma_i(Y)P_i=0\quad(0\le i\le 4),\qquad E(Y)=0
$$
has real dimension at least **2,327**. On the 27,564-dimensional kernel of the first chart the remaining equations therefore have joint rank at most **25,237**.

The extra direction beyond [spectator-derivatives.md](spectator-derivatives.md) is a signed operator. The result supplies an upper bound on the rank needed in an inverse estimate. It leaves open positivity at the four-copy endpoint and makes no assertion about larger copy counts.

## 1. Separate the qubit from the physical sites

Number the five slots from 0 to 4. Write $Q=\mathbb C^2$ for the column index. On the qubits put
$$
   v=|0\rangle^{\otimes4}\otimes |1\rangle,\qquad
   B=\int U^{\otimes5}vv^*(U^*)^{\otimes5}\,dU .
$$
Integrate over the qubit unitary group with normalized Haar measure. Take $Y=Y_{\rm ph}\otimes B$, restoring the slot order. The physical operator is invariant under independent unitaries on the four qutrit sites, under permutations of sites, and under permutations of slots 0 through 3 acting simultaneously on the physical sites on **either side separately**. In particular $Y$ is supported on the required first-four-slot symmetric power. The qubit twirl is real by complex conjugation.

In the Euler maps the right multiplication by the qubit part of $W$ interchanges qubits 3 and 4. Tracing either of those qubits then gives zero since the two unit vectors are orthogonal, for each member of the twirl. For the gauge we impose the stronger condition
$$
      \operatorname{Tr}_{\text{physical slot }3}Y_{\rm ph}=0.       \tag{1}
$$
This removes both terms of the trace-free qubit projection. It remains to give $Y_{\rm ph}$, check (1) and the five Gram conditions, and count an extra direction.

## 2. Ten integer matrices

Use the rational path conventions of [spin-supports.md, §§3–4](spin-supports.md). For a physical label tuple $L$ let $W_L$ be the tensor product of its positive diagonal path metrics and $d_L$ the product of its unitary representation dimensions. Suppress identities on the latter factors. In an orthonormal basis write the physical block as
$$
                d_L^{-1} W_L^{1/2}\Phi_L W_L^{1/2}.                \tag{2}
$$
The equal-letter physical subspace in a chart with $c$ transposed slots is obtained from the full selection procedure by adjoining qubit label $(5-c,-c)$. This has a single path, on which permutations of slots of each kind act trivially. In particular in chart zero let the physical extension from selected rows $I$ be $A_L$ in rational coordinates, with $A_L[I,:]=I_{\lvert I\rvert}$.

The file [physical-pivots.json](physical-pivots.json) specifies a symmetric integer matrix $M_L$ on those rows for each of ten sorted tuples. Its key is a concatenation of the four three-digit partitions. For example 221320410410 means $((2,2,1),(3,2,0),(4,1,0),(4,1,0))$. Put
$$
                     \Phi_L=11664\,A_L M_L A_L^T .                 \tag{3}
$$
All other sorted blocks vanish. Extend by permutations of the sites. For every permutation of equal labels the verifier checks $gM_Lg^T=M_L$ exactly, with $g$ obtained by permuting the path axes of $A_L$ and reading the selected rows. The extension is therefore well defined. The common factor 11,664 clears the denominators in (3). The ten block sizes in file order are $26,16,31,25,20,16,27,21,18,15$.

A numerical search suggested this family. Two constraints on the largest blocks were missing from one sampled linear system. Rechecking whole charts found them. The search, a choice of free coordinates and the numerical fit play no role in the proof. The verifier starts with (3).

## 3. Exact chart tests

For a single physical site, let $R_\pi$ denote the rational path matrix of the diagram at the appropriate transpose count. In the coordinates of (2) its column has entries $d_l (R_\pi)_{ab}/w_b$, with $w_b$ the path weight. This follows from the similarity $W_l^{1/2} R_\pi W_l^{-1/2}$. For each chart the code forms these columns after the prescribed slot permutation and partial transpose.

An indexing detail matters for cycles longer than two. With the output-from-input convention $U_\pi$ of the companion proofs, the code's diagram index $\pi$ in path_algebra5.py stores $D_{\pi^{-1}}$. The wiring routine connects the first diagram above the second, so for zero transposed slots product_diagram returns the composition of the first index with the second. The chart-zero coordinate matrix for acting on kets by $U_\pi$ is accordingly the transpose of the orthonormal block at index $\pi$. In the present column test, simultaneous relabeling by a slot order $g$ uses $g^{-1}\pi g$ since inversion commutes with conjugation. Inversion also commutes with deletion of a slot, the qubit rotation rule and averaging a letter stabilizer. Finally the trace pairing of a real symmetric $Y$ with a word is unchanged when all its permutations are inverted together.

 For (1) it deletes slot 3 from the permutation cycles and multiplies by 3 if that slot was fixed. With $D$ the chart-zero columns and $H$ the new columns it computes $T=HD^T(DD^T)^{-1}$ and checks $TD=H$ over the rationals. Full row rank of $D$ follows from the diagram model. Up to a common nonzero scalar the physical field in the new chart is the application of the integer matrix obtained by clearing denominators of $T$ on each of the four site axes. For (1) the entire resulting field must vanish.

For each other chart the transformed physical operator is supported on the physical equal-letter space on both sides. Indeed permutations within each group of identical letters act trivially on either side, before the transformation on the original side for ordinary letters and the opposite side for capitals. Thus the extension from physical selected rows still applies. Write $I_i$ for those rows and $A$ for this chart's extension in rational coordinates.

For the qubits one may work before the local twirl, since the spin projector commutes with the local action. After conjugating capital slots by the real alternating matrix of [spin-supports.md](spin-supports.md), the qubit ket is, up to sign, $0^p1^{5-p}$ with $p=4,5,3,4,2$ respectively. In each ordinary qubit label the space of multiplicity vectors fixed by permutations of the first $p$ and the last $5-p$ slots has dimension zero or one. The integer group averages in the verifier check this. For each nonzero space the rotation back to the mixed chart uses the qubit map (3) of the spin-support proof. Concretely, multiply a generator of that space by the matrix returned by planes for this label, and clear common scalar factors. Denote the resulting path vector by $q$. Invariance under all local basis changes means the representation factor can be omitted. This procedure tests two, one, three, two and three qubit labels in the five charts. It includes the labels below the fully symmetric one.

In a full physical-plus-qubit tuple let $J$ be the selected rows, $n_q$ the number of qubit paths and $N$ a full left annihilator of the spin columns in the selected coordinates. Use the pivot equations (4) of the spin-support proof. Define the matrix $D_q$ row by row by
$$
           D_q[j,:]=q_{j\bmod n_q}\, A[\lfloor j/n_q\rfloor,:]
                         \qquad (j\in J).
$$
The required check is
$$
          (N D_q)\, \Phi_{\rm chart}[I_i,I_i]\,(N D_q)^T=0 .       \tag{4}
$$
To see this, the raw block in path coordinates is proportional to the physical block tensored with $q q^T$. On selecting $J$ it becomes the middle matrix of (4) extended on both sides by $D_q$. Spin columns and tensors share the same change of basis by positive diagonal square roots. Vanishing of the form on the annihilator of a subspace is invariant under the corresponding congruence. This proves that the checks imply the two-sided Gram conditions. The code clears denominators of $N D_q$, removes zero rows and divides each remaining row by its common divisor.

The arrays here have one local path-pair index per physical site. Their symmetry under site permutations permits storage of just the sorted indices. For a nondecreasing tuple $x_1,\ldots,x_m$ starting at index zero the position is $\sum_{j=1}^m\binom{x_j+j-1}{j}$. At the input, 41 coordinates are from 320 and 410 and another 61 from 221 and 311. At most one of the latter can be present in (3). During a transform the input indices still to process and the output indices already formed are separately symmetric. The routine convert expands one input index, applies the local matrix, and retains each output in sorted order. There is no multiplicity factor when storing the value of a single ordered entry.

For rigor let $b$ bound the absolute entries of (3), using the maximum absolute entry of $M_L$ and the square of the largest absolute row sum of $A_L$. The bound used is $476598419250991452650592$. Let $t$ be the largest absolute row sum of the cleared local map and $h$ that of the cleared annihilators in (4), with $h=1$ in (1). Each integer being tested has absolute value at most $bt^4h^2$. Zero residues suffice once the product of the distinct primes is larger than this bound. The code tests primality and uses respectively 4, 7, 7, 8, 9 primes in charts 0 through 4, and 5 primes in (1), starting at 67,000,019. The largest product has 234 bits. The local transforms check $t$ times the prime against $2^{62}$. In (4) the reduced row products use a check on the inner length times the square of the prime. Construction of the integer tests checks absolute sum bounds before sparse products. Large exact stabilizer and change-of-basis calculations use FLINT.

## 4. Independence

Let $J_0$ be the 1,974 spectator columns of [spectator-derivatives.md](spectator-derivatives.md), and append $Y$. The equation rank is still at most 190 since $E(Y)=0$. The two test families $T$ in that proof vanish on the all-active derivative space used there.

Use the same prime 1,000,003. The sampled equation rows followed by the three-slot alternator tests on site 0 have rank **590** on $J_0$, and **591** when $Y$ is appended. For clarity, the trace of (2) against a product of permutation words uses local coefficients $w_a(R_\pi)_{ab}$ on its path-pair indices. This follows by cyclicity of trace and symmetry of $\Phi$. The qubit factor contributes exactly the indicator that its permutation fixes slot 4. The alternator kills all labels of at most two rows on site 0 by restriction to the three-slot sign representation. The other three sites must then be from 320 and 410 by (3). These are the contractions used in extra_third. The word denominators are checked invertible modulo the prime.

Appending the second tests gives rank 760 on $J_0$. The new column remains independent upon adding rows, whatever its entries in the second tests. Those entries have good denominators since the tests are integral combinations of words. Thus the full augmented rank is at least 761 over the finite field and hence over the rationals. Two different row selections give these same ranks. The difference between this rank lower bound and the equation rank upper bound gives at least $761-190=571$ directions in the joint kernel modulo the all-active derivative space. With the 1,756 directions there, the lower bound is $1756+571=2327$.

## 5. Replay

Use a fresh copy of the endpoint directory. From that directory run

    python -B -u verify_physical5.py

The replay uses Python 3.12, NumPy 2.5.4, SciPy 1.18.1 and python-flint 0.9.0, with assertions enabled. It first builds the exact support and derivative tables from the two companion proofs, then checks the integer tensor and the augmented ranks. The only extra certificate data are the ten integer matrices. Logs are supplied for comparison. Changing the tensor or dropping a qubit sector would require rechecking the displayed assertions.
