import Cycles
/-!
The rounding step for oriented supports. Densities were multiplied by
the cube of the order, and U has an additional factor 144.
-/
namespace Tetrahedron.Finite
open Lean.Grind Std

/-- Cardinality of the remaining low-degree vertices under pruning. -/
theorem low (u v j : Int) (hj : 1 ≤ j) (hv : 0 ≤ v) (h : v ≤ u)
    (h1 : u*v ≤ j*(u+v)) (h2 : u ≤ j*v) :
    u+v ≤ 2*j*j+2*j := by
  have h3 : v ≤ 2*j := by
    by_cases c : v ≤ 2*j
    · exact c
    have t := Int.mul_nonneg (show 0 ≤ u-v by omega) (show 0 ≤ v-j by omega)
    have s := Int.mul_pos (show 0 < v by omega) (show 0 < v-2*j by omega)
    grind
  have t := Int.mul_nonneg (show 0 ≤ j by omega) (show 0 ≤ 2*j-v by omega)
  grind

def upper (k j : Int) : Int :=
    12*(3-k)*(3*j+k)*(3*j+k)+4*(3*j+k)*(3*j+k)*(3*j+k)
      -3*(4*j+1)*(4*j+1)*(4*j+1)+54*j*(j+1)

/-- These are all three residues. The gap to the target count
    multiplied by six cannot be a positive multiple of six. -/
theorem residues (j : Int) (hj : 1 ≤ j) :
    upper 0 j < 864 ∧ upper 1 j < 1024 ∧ upper 2 j < 992 := by
  unfold upper
  by_cases h : 4 ≤ j
  · have d : 0 ≤ j-4 := by omega
    have t := Int.mul_nonneg d d
    have u := Int.mul_nonneg d t
    grind
  · have c : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases c with c | c | c <;> subst j <;> decide

/-- The integer version of the bipartite out-degree bound.
    x is n minus total out-degree. y is the positive part of
    j minus cross out-degree. h is internal out-degree. -/
theorem cost (x y h : Int) (hx : y ≤ x+h) (hy : 0 ≤ y) :
    y*y ≤ x*(x+1) + 2*h*y := by
  have t := Int.mul_nonneg hy (show 0 ≤ x+h-y by omega)
  by_cases c : 0 ≤ x
  · by_cases k : x ≤ y
    · have b := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y-x by omega)
      grind
    · have b := Int.mul_nonneg (show 0 ≤ x-y by omega) (show 0 ≤ x-y by omega)
      grind
  · have b := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x-1 by omega)
    have s := Int.mul_nonneg hy (show 0 ≤ -x by omega)
    have u := Int.mul_nonneg hy hy
    grind

theorem cubic (d : Int) (hd : 0 ≤ d) :
    -d*d*d + 48*d*d ≤ 16384 := by
  have t : 0 ≤ (d-32)*(d-32) := by
    by_cases c : 32 ≤ d
    · exact Int.mul_nonneg (by omega) (by omega)
    · have t := Int.mul_nonneg (show 0 ≤ 32-d by omega) (show 0 ≤ 32-d by omega)
      grind
  have h := Int.mul_nonneg t (show 0 ≤ d+16 by omega)
  grind

end Tetrahedron.Finite
#print axioms Tetrahedron.Finite.low
#print axioms Tetrahedron.Finite.residues
#print axioms Tetrahedron.Finite.cost
#print axioms Tetrahedron.Finite.cubic
