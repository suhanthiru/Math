import Cycles
/-!
Receiver-set argument. These are the two inequalities after substituting
the conditional counts. All quantities belong to an ordered field.
-/
namespace Tetrahedron.Receiver
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

private theorem sq (x : K) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have n : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg n n
    grind

/-- Endpoints of a marked pair outside the receiving set have degrees
    d ≤ e. The shared link X obeys X² ≤ W + Z. The statement clears
    2 d e from the edge estimate with remainder d/2. -/
theorem perEdge (d e W Z X : K)
    (hd : 0 ≤ d) (hde : d ≤ e) (hW : 0 ≤ W) (hX : X*X ≤ W+Z) :
    2*d*e*X+d*d*e ≤ d*e*(d+e)+e*W+d*Z := by
  have hp : 0 ≤ e-d := by grind
  have hq : 0 ≤ W+Z-X*X := by grind
  have h1 := OrderedRing.mul_nonneg hp hW
  have h2 := OrderedRing.mul_nonneg hd hq
  have h3 := OrderedRing.mul_nonneg hd (sq (X-e))
  grind

/-- The moment bound with all ordered triple counts retained.
    SSS, SSB, SBB, BBB are probabilities with the designated order.
    E is the pair probability on the complement of the receiver;
    F counts one direction across its cut. -/
theorem charge (a SSS SSB SBB BBB E F W V T U J L X : K)
    (hSSB : SSB+W = a*a*(1-a))
    (hSBB : SBB ≤ X+2*(1-a)*F-U)
    (hBBB : BBB ≤ 3*(1-a)*E-3*V+T)
    (hL : T ≤ L) (hX : 2*X+L ≤ 2*(V+W))
    (hR : 3*J+SSS ≤ 3*a*(a*a+E+2*F)) :
    6*U+L ≤ 6*(a*a+E+2*F)-2*(SSS+3*SSB+3*SBB+BBB)-6*J := by
  grind

end Tetrahedron.Receiver
#print axioms Tetrahedron.Receiver.perEdge
#print axioms Tetrahedron.Receiver.charge
