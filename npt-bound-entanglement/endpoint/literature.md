# Separate literature track, 27 December 2026

The research target is $q_n(1/2,C)\ge0$ on complex matrices of rank at most two for qutrits, starting at $n=4$. Here $t=-\alpha$ and the Werner numerator is $I-tF$.

[Islam Faisal, arXiv:2611.34921v2, 1 December](https://arxiv.org/abs/2611.34921v2) reports existence of NPT bound entanglement for each local dimension $d\ge3$. [Theorem 1, Table I and Theorem 2(c)](https://arxiv.org/pdf/2611.34921v2#page=3) include the qutrit state proportional to $1579I-543F$. With $p=(3t-1)/(3-t)$ the upper qutrit value $25/2097$ corresponds to $t=543/1579$, whereas $p=1/5$ at $t=1/2$. The implication from larger to smaller $t$ goes in the wrong direction for using this result to close the endpoint. This is a report of the preprint, without an independent audit of its proof.

The n-copy bound of [T. S. Tomar](https://hexagonmath.org/2611.00464v1) and the [Mishra–Senthilkumar four-replica note](https://github.com/anshM123/werner-npt-research/tree/7d358036d24acc3bf7efa35075dff964cce25067/four-replica-notes) are the current comparison points for four copies. The latter reports equality at the endpoint for Hermitian matrices, leaving unrestricted non-Hermitian matrices open. See also [initial source inventory](../literature.md) and the local copies under references. Targeted searches on 27 December did not locate a verified unrestricted endpoint proof or a negative rank-two witness. This search makes no priority claim.

A targeted follow-up for the one-site statement found [Equality cases and every-copy results for the Werner endpoint inequality, Theorem 5.2](https://hexagonmath.org/pdf/2611.00466v1#page=12). That theorem gives a neighborhood of a product plane $U\otimes\chi$, with a common spectator $\chi$ and two independent first-site factors. The hypothesis in one-site.md is different. Only one nonzero vector of the range or co-range must factor across one cut, and there is no neighborhood restriction on the second vector. I did not find a source resolving the general case in this scan. No priority claim is made.


The [Mishra–Senthilkumar notes, Section 8](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md) formulate the spin-wedge classification $\mathrm{ZC}_n$, discuss its two-copy case, and describe the qubit-supported argument used here. Follow-up searches for three-copy equality located [Tomar's equality paper](https://hexagonmath.org/2611.00466v1) and [the undistillability paper](https://hexagonmath.org/2611.00464v1) but did not identify a classification of all three-copy qutrit zeros. The argument in zeros-three.md uses the exact qutrit data of the latter. I make no claim of priority.


The 28 December search on neighborhoods identified [Tomar, Theorems 5.1 and 5.2, Appendix B, and Conjecture 7.1](https://www.mefyi.com/papers/werner-endpoint-inequality/werner-endpoint-inequality.pdf#page=10) as directly relevant. That work gives local results for generic qubit frames and for product planes assuming positivity one copy lower. Its two-copy Corollary 3.3 classifies the zero planes. The spin-neighborhood argument here uses all essential sites without the generic conditions and the endpoint hypothesis only on the spectators. It gives an unspecified positive constant in the type of inequality of Conjecture 7.1 at two copies and three qutrit copies. It does not prove the proposed sharp constant.


On 28 December I checked the separate two-site one-sided separability
question against the [explicit conjecture and tests in §11](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/compression-notes/NOTES.md#L1048-L1064)
and [§6](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/compression-notes/NOTES.md#L292-L335)
of the Mishra–Senthilkumar notes. The two-copy threshold of
[Fu et al.](https://arxiv.org/abs/2607.21367) implies positivity under
partial transpose of every such compression. The proof in one-sided.md
gives separability with a determinant-dependent identity subtraction.
Searches for one-sided Werner projections, two-copy separability and
entanglement-breaking versions did not turn up a resolution of the
full plane question. No priority claim is made.


On 28 December, a further search identified
[Johnston and Lovitz, arXiv:2612.34897v1](https://arxiv.org/abs/2612.34897v1).
They claim absolute undistillability for a family of NPT states, allowing
an arbitrary global unitary before taking tensor powers. For two
qutrits their [Theorem 5](https://arxiv.org/pdf/2612.34897#page=3)
suffices at spectral ratio at most $1+2.02/2=2.01$. The Werner
numerator at $t=1/2$ has ratio three. Their Example 3 includes
this value for **one copy**. Their [open questions](https://arxiv.org/pdf/2612.34897#page=4)
explicitly discuss the unresolved all-copy implication. The related
[Blakaj et al. paper, arXiv:2611.37775v2](https://arxiv.org/abs/2611.37775v2)
concerns zero distillable key for a certified family. Those reports
are recorded separately from our endpoint tests. No independent
verification of these preprints is proposed here.

On 28 December I searched for the four-site one-identity projection,
its Ky Fan formulation and the endpoint with vanishing partial traces.
The closest references I located are the four-replica method in
[Tomar](https://hexagonmath.org/2611.00464v1), the qubit equality
argument in [Mishra–Senthilkumar, §8](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md)
and [their Hermitian four-copy results](https://github.com/anshM123/werner-npt-research/tree/7d358036d24acc3bf7efa35075dff964cce25067/four-replica-notes).
I did not locate the particular weighted sector inequality (1) of
single-four.md or an unrestricted four-copy endpoint proof in this
search. There is no priority claim.

On 28 December at about 12:36 UTC I checked for four-copy qutrit
bounds near 0.49999, results for arbitrary complex witnesses at the
endpoint, and recent NPT existence claims. The [author's current
summary](https://www.mefyi.com/papers/werner-states-copies/) reports
Tomar's qutrit four-copy result through 0.4979. I also checked the
[Mishra–Senthilkumar project](https://github.com/anshM123/werner-npt-research).
I did not find an unrestricted qutrit four-copy endpoint resolution in
this search. Results on undistillability away from the endpoint,
including the general existence claims above, remain a separate track.


At about 13:43 UTC on 28 December I repeated the search for four-copy qutrit bounds including 0.499999, the unrestricted endpoint, and arbitrary-copy trace-norm inequalities on local qubit supports. I again found [Tomar's 0.4979 result](https://www.mefyi.com/papers/werner-states-copies/), [the endpoint equality paper](https://hexagonmath.org/2611.00466v1) and the [Mishra–Senthilkumar project](https://github.com/anshM123/werner-npt-research). In particular the [uniform-average test in the pinned Section 9](https://github.com/anshM123/werner-npt-research/blob/7d358036d24acc3bf7efa35075dff964cce25067/support-and-projector-notes/NOTES.md#L1573-L1580) uses a different average than the adaptive argument in this project. I did not find an unrestricted endpoint resolution or an identical adaptive bound in this search. No priority claim is made.

At 18:18 UTC on 28 December a new search for arbitrary complex four-copy qutrit witnesses and all-copy Werner endpoints again located [Tomar, Theorems 1.2–1.4](https://hexagonmath.org/pdf/2611.00464v1#page=2) and the [Mishra–Senthilkumar project](https://github.com/anshM123/werner-npt-research), including its Hermitian and two-sector results. It did not identify a matching unrestricted four-copy proof or exact negative witness. The separate NPT search again located [Faisal](https://arxiv.org/abs/2611.34921v2), [Johnston and Lovitz](https://arxiv.org/abs/2612.34897v1) and [Blakaj et al.](https://arxiv.org/abs/2611.37775v2). The scope distinctions above continue to apply. This is a targeted search and makes no priority claim.
