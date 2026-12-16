import Cycles

/-!
Algebraic implications used in the layered apex theorem. The inputs
from combinatorics are explicit copositivity and coefficient bounds.
All statements work over an arbitrary linearly ordered field.
-/
namespace Tetrahedron.Apex
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

private theorem sq (x : K) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have n : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg n n
    grind

/-- A lower bound after adding the layers with two marked colours.
    d is the weight 5u+2v. Only the case t at least d needs a bound. -/
theorem two (a b c d t : K) (hd : 0 ≤ d) (ht : d ≤ t)
    (h0 : 0 ≤ a+2*b*d+c*d*d) (h1 : -d ≤ b) (h2 : 1 ≤ c) :
    (t-d)*(t-d) ≤ a+2*b*t+c*t*t := by
  have x : 0 ≤ c-1 := by grind
  have y : 0 ≤ t+d := by grind
  have z := OrderedRing.mul_nonneg x y
  have u : 0 ≤ t-d := by grind
  have v : 0 ≤ 2*(b+d)+(c-1)*(t+d) := by grind
  have := OrderedRing.mul_nonneg u v
  grind

/-- Homogeneous quadratic bound after adding all-marked layers.
    The last input is copositivity at the zero of q+4z, with factors
    cleared, used only when that zero is nonnegative. -/
theorem three (a b q z : K) (hz : 0 ≤ z) (h : 0 ≤ q+4*z)
    (hb : 5*q ≤ 4*b)
    (hp : 0 ≤ q → q*q ≤ a)
    (hn : q ≤ 0 → 0 ≤ 16*a-8*b*q+5*q*q) :
    5*(q+4*z)*(q+4*z) ≤ 16*(a+2*b*z+5*z*z) := by
  have p : 0 ≤ 4*b-5*q := by grind
  by_cases t : 0 ≤ q
  · have h1 := hp t
    have h2 := sq q
    have h3 := OrderedRing.mul_nonneg p hz
    grind
  · have h1 := hn (by grind)
    have h2 := OrderedRing.mul_nonneg p h
    grind

/-- d is the deficit of a mean link, h the excess of the two-new
    coefficient. Multiplication by 240 clears all denominators. -/
theorem insertion (x y d h : K) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hd : 0 ≤ d) (he : 0 ≤ h → 45*h*h ≤ 16*d) :
    0 ≤ 720*x*x*d - 720*x*y*h + 64*y*y := by
  have hs := sq x
  have ht := sq y
  by_cases p : 0 ≤ h
  · have h1 : 0 ≤ 16*d-45*h*h := by grind
    have h2 := OrderedRing.mul_nonneg hs h1
    have h3 := sq (45*x*h-8*y)
    grind
  · have h1 : 0 ≤ -h := by grind
    have h2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hx hy) h1
    have h3 := OrderedRing.mul_nonneg hs hd
    grind

end Tetrahedron.Apex
#print axioms Tetrahedron.Apex.two
#print axioms Tetrahedron.Apex.three
#print axioms Tetrahedron.Apex.insertion
