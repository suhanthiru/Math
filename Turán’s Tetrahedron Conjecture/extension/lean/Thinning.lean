import Cycles
/-!
Algebraic part of the graph-thinning argument.  The determinant lower
bounds in the triangle statement follow in the note by adding a
nonnegative diagonal to a Gram matrix. The unordered pairs of three
slots are indexed cyclically.
-/
namespace Tetrahedron.Thinning
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

private theorem sq (x : K) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have n : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg n n
    grind

/-- At most one vertex points to both the other vertices. -/
theorem forks (a b c d e f : K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (had : a+d ≤ 1) (hbe : b+e ≤ 1) (hcf : c+f ≤ 1) :
    a*f + b*d + c*e ≤ 1 := by
  have ma : 0 ≤ 1-a := by grind
  have mb : 0 ≤ 1-b := by grind
  have mc : 0 ≤ 1-c := by grind
  have m1 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ma mb) mc
  have m2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ha hb) hc
  have m3 := OrderedRing.mul_nonneg ha (show 0 ≤ 1-c-f by grind)
  have m4 := OrderedRing.mul_nonneg hb (show 0 ≤ 1-a-d by grind)
  have m5 := OrderedRing.mul_nonneg hc (show 0 ≤ 1-b-e by grind)
  grind

/-- The three fork probabilities are r,s,t. The three products of
    diagonal corrections are A,B,C. -/
theorem determinant (A B C D r s t : K)
    (hd : 0 ≤ D) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ha : A ≤ D) (hb : B ≤ D) (hc : C ≤ D)
    (h : r+s+t ≤ 1) : r*A+s*B+t*C ≤ D := by
  have p1 := OrderedRing.mul_nonneg hr (show 0 ≤ D-A by grind)
  have p2 := OrderedRing.mul_nonneg hs (show 0 ≤ D-B by grind)
  have p3 := OrderedRing.mul_nonneg ht (show 0 ≤ D-C by grind)
  have p4 := OrderedRing.mul_nonneg hd (show 0 ≤ 1-r-s-t by grind)
  grind

/-- The three reciprocal square roots on the edges are x,y,z.
    The six u-values are paired into opposites (a,d), (b,e), (c,f). -/
theorem triangle (a b c d e f x y z L : K)
    (hx : a*a+d*d = 1+x*x)
    (hy : b*b+e*e = 1+y*y)
    (hz : c*c+f*f = 1+z*z)
    (hl : L ≤ 1+2*x*y*z-x*x-y*y-z*z) :
    L ≤ 2*((1-a*f)+(1-b*d)+(1-c*e)-(1-x*y*z)) := by
  have h1 := sq (a-f)
  have h2 := sq (b-d)
  have h3 := sq (c-e)
  grind

/-- A nontriangle needs only the one surviving wedge. -/
theorem wedge (a b r s : K)
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (hr : 0 ≤ r) (hs : s ≤ 1) (hc : r ≤ 2*(1-a)) :
    r*s ≤ 2*(1-a*b) := by
  have h1 := OrderedRing.mul_nonneg ha (show 0 ≤ 1-b by grind)
  have h2 := OrderedRing.mul_nonneg hr (show 0 ≤ 1-s by grind)
  grind

/-- W is t^2 times the defect of the common cover bound.
    Completing the square permits a charge depending on Z. -/
theorem shift (W s u Z k : K) (h : W ≤ 2*k*(s-u)-k*k) :
    W-(s-Z)*(s-Z) ≤ 2*k*(Z-u) := by
  have := sq (s-Z-k)
  grind

/-- The integrated charge from the shift, with e-m denoted by d. -/
theorem absorb (d k : K) : 8*k*d ≤ d*d+16*k*k := by
  have := sq (d-4*k)
  grind

end Tetrahedron.Thinning
#print axioms Tetrahedron.Thinning.forks
#print axioms Tetrahedron.Thinning.determinant
#print axioms Tetrahedron.Thinning.triangle
#print axioms Tetrahedron.Thinning.wedge
#print axioms Tetrahedron.Thinning.shift
#print axioms Tetrahedron.Thinning.absorb
