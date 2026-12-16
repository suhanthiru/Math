import Receiver

/-!
Ordered-field parts of the overlapping-clique proof.
All denominators in the arguments below have been cleared.
-/
namespace Tetrahedron.Reserve
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

private theorem sq (x : K) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have n : 0 ≤ -x := by grind
    have := OrderedRing.mul_nonneg n n
    grind

/-- The first tight clique has size 1-z, with reserve mass normalized
    to one. The alternatives in the proof bound the second moment R. -/
theorem overlap (z F R U : K) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h1 : F*F ≤ U) (h2 : (1-z)*(1-z)*z ≤ U)
    (h3 : R ≤ (1+z)*F-z) (h4 : R ≤ (1-z)*z*z+z) :
    R ≤ 2*U := by
  by_cases h : 1 ≤ 5*z
  · have a : 0 ≤ 5*z-1 := by grind
    have b : 0 ≤ 5-z := by grind
    have c := OrderedRing.mul_nonneg a b
    have d := sq (4*F-1-z)
    grind
  · have a : 0 ≤ 1-5*z := by grind
    have c := OrderedRing.mul_nonneg hz a
    have d := OrderedRing.mul_nonneg hz (sq z)
    grind

/-- Bound on the selected H-volume by the first full box and the
    trivial bounds on the rest. -/
theorem selected (q u : K) (hu : 0 ≤ u) (hle : u ≤ q) :
    5*u*u*u + 8*(q-u)*u*u ≤ 5*q*q*q := by
  have a : 0 ≤ q-u := by grind
  have h : 0 ≤ q := by grind
  have b := OrderedRing.mul_nonneg hu h
  have c := sq q
  have d := sq u
  have f : 0 ≤ 5*q*q+5*q*u-3*u*u := by
    have t := OrderedRing.mul_nonneg hu a
    grind
  have g := OrderedRing.mul_nonneg a f
  grind

/-- First branch of the upper envelope for the loss from the
    preceding reserve. -/
theorem small (y t : K) (hy : 0 ≤ y) (ht : 0 ≤ t) :
    225*y*t*t - 125*t*t*t ≤ 108*y*y*y := by
  have p : 0 ≤ 5*t+3*y := by grind
  have h := OrderedRing.mul_nonneg p (sq (5*t-6*y))
  grind

/-- At y at least 1/2, the increasing envelope is evaluated at 11/20. -/
theorem large (y t : K) (hy : 1 ≤ 2*y) (ht : 0 ≤ t) (hu : 20*t ≤ 11) :
    72000*y*t*t-40000*t*t*t ≤ 21780*y-6655 := by
  have a : 0 ≤ 11-20*t := by grind
  have b : 0 ≤ 2*y-1 := by grind
  have c : 0 ≤ 11+20*t := by grind
  have r := OrderedRing.mul_nonneg ht a
  have s := OrderedRing.mul_nonneg b c
  have p : 0 ≤ 180*y*(11+20*t)-5*(121+220*t+400*t*t) := by grind
  have h := OrderedRing.mul_nonneg a p
  grind

/-- The two tangents for the upper half of the interval. -/
theorem tangents (x : K) (h : 1 ≤ 2*x) :
    0 < 21000*x*x*x+7500*x*x-28980*x+10255 ∧
    0 < 21000*x*x*x-28980*x+13855 := by
  have a : 0 ≤ 21000*x+31440 := by grind
  have b : 0 ≤ 21000*x+28560 := by grind
  have r := OrderedRing.mul_nonneg a (sq (100*x-57))
  have s := OrderedRing.mul_nonneg b (sq (25*x-17))
  grind

end Tetrahedron.Reserve
#print axioms Tetrahedron.Reserve.overlap
#print axioms Tetrahedron.Reserve.selected
#print axioms Tetrahedron.Reserve.small
#print axioms Tetrahedron.Reserve.large
#print axioms Tetrahedron.Reserve.tangents
