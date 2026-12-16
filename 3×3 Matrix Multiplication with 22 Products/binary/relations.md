# Pair independence outside a line through the center

Everything on this page is over $\mathbb F_2$. Use trace order and the quotient ranks in the [main note](README.md). The calculation uses no restriction on the two other centers.

**Proposition.** Suppose a 23-product expansion of $T=W+\sum_{i=1}^{20}A_i B_i C_i$ exists. Let $p$ be the first center, $L$ a line through $p$ containing exactly three occurrences in this mode. Assume the line has fewer than two points of matrix rank one. Index the twenty products **outside** $L$ by $i$, writing their factors as $U_i,V_i,Z_i$. Both lists
$$
 ((U_i\bmod L)\otimes V_i)_{i=1}^{20},\qquad
 ((U_i\bmod L)\otimes Z_i)_{i=1}^{20}
$$
are linearly independent. The third occurrence on the line need not be the transverse product of $W$. In particular this applies to every direction line except classes 478 and 480. Cyclically permuting modes gives the corresponding statements at the other two centers.

If $R(L)\ge20$, the result is immediate. A dependence would let us absorb one product into the third factors of the others. The only relevant lower bounds below 20 are 19 at classes 481, 482 and 483. Conversely, all four-occurrence cases in these three classes have already been excluded by the [four-product lift search](README.md).

## Reduction to the recorded optima

Assume a dependence in the first list. The span has dimension exactly 19 by the lower bound. Choose a basis from it. Absorb the extra product into this basis to obtain a minimal decomposition $(u_i,v_i,w_i)_{i=1}^{19}$ modulo the line. Its 19 paired factors $v_i\otimes w_i$ are independent by minimality. Its first factors use a common linear section of the quotient, given by least integer representatives in bit order. These representatives are characterized by zero bits in the leading pivot positions of a reduced basis of $L$.

Use all the recorded optima of the line quotient. The symmetries used there preserve the tensor and line and the center may go to any one of the three points. Transposing and exchanging the other modes can interchange the two dependence tests. We run both, and try all three center positions. For the first test, list every nonzero simple point in the 19-dimensional pair span, including its original basis elements. Write it uniquely as
$$
 u\otimes v=\sum_i\delta_i u_i\otimes v_i .
$$
To do this, for each of the 127 nonzero first factors intersect the span with $u\otimes\mathbb F_2^9$ by elimination. The most general restoration of the twentieth exterior product now has third factors $w_i+\delta_i h$ at the nineteen positions and $h$ at the new position.

Take $q\in L$ independent of $p$ and $f$ with $f(p)=0,f(q)=1$. Representatives modulo $p$ at the first nineteen positions are $u_i+n_iq$ for arbitrary bits $n_i$. The new representative is $u+\epsilon q$ with another arbitrary bit. The remaining product, the survivor in the line, has first factor $q$ modulo $p$. For some $b,c$ we therefore need
$$
 \begin{aligned}
 P &= T(f)+\sum_i(f(u_i)+n_i)v_i\otimes w_i\\
   &= d\otimes h+b\otimes c,\\
 d &= (f(u)+\epsilon)v+\sum_i\delta_i(f(u_i)+n_i)v_i .
 \end{aligned}
$$
The matrix $P$ has rank at least two. Otherwise the original nineteen products with these first-factor representatives and at most one product at $q$ give $T_{\langle p\rangle}$ in at most twenty products. Thus it suffices to walk the $2^{19}$ possible $P$, retain only rank two, and try all six ordered simple splittings. Keep a splitting if its first vector is the computed $d$. This fixes $h,b,c$, so we have a complete list of 21 terms modulo $p$. Reversing $v_i,w_i$ and transposing the slice gives the second test.

Verify the point quotient and run the exact [tangent criterion](tangent.py) at **every** position, allowing the exterior product list to contain the distinguished term. With $\ell(p)=1$ the residual is $T(\ell)+\sum_i\ell(U_i)V_i\otimes Z_i$, now summing over all 21 products at the point. Membership in
$$
 \langle V_i\otimes Z_i\rangle_i
 + V_j\otimes\mathbb F_2^9 + \mathbb F_2^9\otimes Z_j
$$
for any $j$ is necessary and sufficient.

## Results and replay

| Line | Representative | Optima | Rank-two matrices | Lifts, first test | Lifts, second test | Distinct point lists | W |
|---|---|---:|---:|---:|---:|---:|---:|
| 481 | 1, 20 | 1,053 | 5,832 | 22,680 | 18,444 | 19,478 | 0 |
| 482 | 1, 84 | 162 | 480 | 888 | 888 | 864 | 0 |
| 483 | 1, 160 | 316 | 2,761 | 11,628 | 5,348 | 8,998 | 0 |

The two tests together give 59,876 reconstructed lists. The distinct-list column only identifies permutations and identical first cosets in the chosen coordinates, for a fixed center. It does not count global symmetry orbits.

~~~
python -B replay.py --replay c481 c482 c483
python -B relcert.py --both
~~~

For a complete replay include the lower-bound prerequisites of [replay.py](replay.py) as described in the main note. The first command regenerates the 19-product solution files in a temporary folder and compares them to recorded hashes. The second checks that the local inputs have those hashes and compiles [relation.rs](relation.rs) in a fresh subfolder. Its default is a full Gray-code search. With the extra switch it also runs [relation.py](relation.py), which finds the simple extensions as kernels after projecting away each possible first vector and obtains the low-rank fiber by the four-dimensional probe method of [crosslift.py](crosslift.py). Both methods verify all the restored point identities. The Python method reruns the final tangent check once per distinct list and checks the stated distinct counts. [The run record](proofs/relations.json) includes the other counts and input hashes.

This eliminates dependent exterior pairs. It leaves the case where both lists are independent.
