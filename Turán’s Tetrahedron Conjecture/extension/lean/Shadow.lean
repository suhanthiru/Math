import Cycles

/-!
Reduction of the pair-cover bound to conditional moment inequalities.
The statements use arbitrary linearly ordered fields and no external packages.
-/
namespace Tetrahedron.Shadow
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

private theorem sq (x : K) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have n : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg n n
    grind

/-- The local excess of a missing pair with an isolated third slot. -/
theorem excess (d q m : K) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (h : m ≤ d*(3*q-d)) :
    8*d*m ≤ 12*q*m + d*d*d := by
  by_cases c : 0 ≤ 2*d-3*q
  · have p : 0 ≤ d*(3*q-d)-m := by grind
    have h1 := OrderedRing.mul_nonneg c p
    have h2 := OrderedRing.mul_nonneg hd (sq (d-2*q))
    grind
  · have p : 0 ≤ 3*q-2*d := by grind
    have h1 := OrderedRing.mul_nonneg p hm
    have h2 := OrderedRing.mul_nonneg hd (sq d)
    grind

/-- The last three moment inequalities imply the exact squared constant.
    q is the regularized ratio. D and V denote the star and path weights. -/
theorem bound (q U D V L X W : K)
    (hx : 0 ≤ X) (hw : 0 ≤ W) (hd : V ≤ D)
    (hc : 2 ≤ 12*q*L + 6*X + D + 2*V)
    (he : 1+4*(D+V+X+W) ≤ 12*q*U)
    (hj : 2*((2*U+L)*(2*U+L)) ≤ 4*(D+V+W)+3*q*L) :
    260 ≤ 841*q*q := by
  have h := sq (104*U+52*L-87*q)
  grind

end Tetrahedron.Shadow
#print axioms Tetrahedron.Shadow.excess
#print axioms Tetrahedron.Shadow.bound
