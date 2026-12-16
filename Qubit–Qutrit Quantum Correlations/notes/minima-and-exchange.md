# Further notes, 15 December

The current proofs are in the manuscript. The arguments here explain why the tests were chosen.

* The potential boundary minimizer problem reduces to two ranks. All zero joint cells
  disappear at any nonproduct nonpositive local minimum with two biases. On rank
  deficient Bob, the unitary first derivative into the missing Bob line forces
  the two independent log-odds operators to leave Bob's support invariant.
  This gives precisely the planes spanned by a Q and R ray. See the manuscript
  section on local minima. Searching arXiv and the topical literature for
  stationary CQC minima or boundary conditions gave no direct match.
* The average under F2 tensor F3 and its powers preserves both tables in the
  Fourier-invariant case and yields one line plus the symmetric plane already
  covered by the odds bound. This gives full-rank entangled examples.
* For each pair of Bob rays, averaging the state with its reflection across
  their span erases the two outcome splits. This operation need not decrease
  G for any of the nine choices. See src/reflections.py, seed 71883, a
  strictly positive gap. This is only an obstruction to a proposed reduction.
* A direct independent argument for the sharp qutrit discrimination constant
  starts with the dual frame norm. The resulting quartic L has an especially
  small sum of squares when one retains both the mixed and the holomorphic
  degree-two features of w. The script src/triangular.py found a negative
  coefficient for one block with mixed features only. The larger
  degree-six lift in src/tri_sos.py did give numerical positivity.
  Then src/tri_short.py identified a four-parameter affine family after adding
  holomorphic features. In the order of that script, a feasible rational choice
  is (24,4,29,5,53,13,1)/16 for the seven Weyl terms and 3 times the
  outer product of (-4,1,-2) for the last block. The identity in the paper
  is checked from scratch by src/check_tri.py using Z[omega], with no
  optimization or supplied polynomial data. The Evidence Press preprint
  reports the same sharp 8/3 and equality cases. Our entropy envelope
  conditions on the first two posterior moments and gives 0.10685716065...
  for the orthogonal equal prior family. Literature searches for the
  quartic proof and this particular envelope found no matching publication.
* The experimental rare-outcome radial tests hold the Bob marginal and a
  qubit reference fixed and interpolate linearly from their product.
  src/rare_hessian.py uses the Hessians or slopes of the mean of the two
  crossed lower bounds, specialized to the single ray events. Numerical
  improvement at 1/3 relative to an altered overlap of .45 merits further study.
  A slope or curvature failure there would not imply any violation of CQC.
