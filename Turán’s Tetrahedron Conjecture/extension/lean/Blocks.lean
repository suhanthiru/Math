import Cycles

/-!
Exact field identities for the disjoint-block bound. Variables are ordinary
nonnegative masses in an arbitrary linearly ordered field. The link counts
leading to h² ≤ 2L and the concavity argument for the endpoints are separate.
-/
namespace Tetrahedron.Blocks
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

private theorem sq (x : K) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have n : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg n n
    grind

/-- Divide the loss for two different blocks by b² and multiply by
    2q(a). The bound then becomes a square. -/
theorem pairs (a b u v h L : K) (hh : h*h ≤ 2*L) :
    2*a*u*b*v - b*b*v*v ≤
      2*a*a*u*u*L + 2*a*u*b*v*(1-h) := by
  have z : 0 ≤ 2*L-h*h := by grind
  have t := OrderedRing.mul_nonneg (sq (a*u)) z
  have r := sq (a*u*h-b*v)
  grind

/-- Midpoint inequality with denominators cleared and both sides squared. -/
theorem midpoint (x y : K) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    8*(x*x+x*y+y*y)*(x*x+x*y+y*y) ≤
      9*(x+y)*(x+y)*(x*x+y*y) := by
  have h := OrderedRing.mul_nonneg hx hy
  have f := sq x
  have g := sq y
  have z : 0 ≤ x*x+4*x*y+y*y := by grind
  have t := OrderedRing.mul_nonneg (sq (x-y)) z
  grind

/-- Coupling the three classes. Here s² is the marked pair probability
    and t is the largest preceding block mass. -/
theorem couple (s t : K) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    3*s*s*t ≤ 2*s*s*s+t*t*t := by
  have z : 0 ≤ 2*s+t := by grind
  have h := OrderedRing.mul_nonneg (sq (s-t)) z
  grind

/-- The one-block bound, clearing the common denominator 24.
    The residual controls unequal neighbouring block sizes. -/
theorem single (a b l : K) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hu : a ≤ 1) :
    8*(a*a*a-b*b*b)+(7*a+8*b)*(a-b)*(a-b) ≤
      24*a*a*(a-b)-24*a*a*(2*a-1-b)*l+16*a*a*a*l*l := by
  have z : 0 ≤ 1-a := by grind
  have h := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (sq a) z) hl
  have j := OrderedRing.mul_nonneg ha (sq (4*a*l-3*(a-b)))
  grind

end Tetrahedron.Blocks
#print axioms Tetrahedron.Blocks.pairs
#print axioms Tetrahedron.Blocks.midpoint
#print axioms Tetrahedron.Blocks.couple
#print axioms Tetrahedron.Blocks.single
