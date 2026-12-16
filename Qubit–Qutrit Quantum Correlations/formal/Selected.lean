import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebra of the selected-outcome argument. In particular the determinant
is the direct test in the second implementation, while the polynomial
is the one checked by the integer Python implementation. No entropy or
interval algorithm is postulated as a Lean theorem in this file.
-/
namespace CQC.Selected
noncomputable section

theorem shifted_entry (a b : ℝ) :
    let u := a+3*b-2
    let v := 3*a+b-2
    (a+b-2/3)/2 + u*v/24 = a/3 + (4+v)*u/24 := by
  dsimp
  ring

theorem determinant (a b l n D k W J : ℝ) (h : (1-a-l*W)*J = W) :
    (1-a-l*W)*((a*(1-k)+k*l+k*J*l^2)*(n+J*(b-D)^2)
                  -k*(D-J*l*(b-D))^2) =
    (1-k)*(a*(1-a)*n) - k*((1-a)*(D^2-l*n)) +
      W*((1-k)*a*((b-D)^2-l*n)+k*l*b^2) := by
  have heq :
      (1-a-l*W)*((a*(1-k)+k*l+k*J*l^2)*(n+J*(b-D)^2)
                  -k*(D-J*l*(b-D))^2) =
      (1-k)*(a*(1-a)*n) - k*((1-a)*(D^2-l*n)) +
        W*((1-k)*a*((b-D)^2-l*n)+k*l*b^2) +
      ((1-a-l*W)*J-W)*(a*(1-k)*(b-D)^2 + k*l*(b^2-D^2) + k*l^2*n) := by
    ring
  rw [heq,h,sub_self,zero_mul,add_zero]

theorem cap_identity (r c k : ℝ) :
    r^2*(1-k*c)^2-4*c*(r-c)*(1-k*r) =
    ((1+k*c)*r-2*c)^2 := by ring

theorem cap (r c k D : ℝ)
    (hr : 0 < r) (hcr : c ≤ r) (hk : 0 ≤ k)
    (hkr : 0 < 1-k*r) (hd : 0 < r+(r-c)*D)
    (hb : D ≤ 4*k*c/(1-k*c)^2) :
    (r-c)*D / (r*(r+(r-c)*D)) ≤ k := by
  have hkc : 0 < 1-k*c := by nlinarith
  have h1 := (le_div_iff₀ (by positivity : 0 < (1-k*c)^2)).mp hb
  have h2 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ (r-c)*(1-k*r) from mul_nonneg (sub_nonneg.mpr hcr) hkr.le)
  have h3 := mul_nonneg hk (sq_nonneg ((1+k*c)*r-2*c))
  rw [← cap_identity] at h3
  apply (div_le_iff₀ (mul_pos hr hd)).mpr
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hkc)
  linarith only [h2,h3]

theorem parabola (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (1-p-q)*(1+(p+q)/5)*(4/5+26*p/25+21*q/25)
      ≤ 4/5+2*p/5+q/5 := by
  have h := mul_le_mul_of_nonneg_right
    (show (1-p-q)*(1+(p+q)/5) ≤ 1-4*(p+q)/5 by
      nlinarith [sq_nonneg (p+q)])
    (show 0 ≤ (4/5+26*p/25+21*q/25) by positivity)
  nlinarith [mul_nonneg hp hq]

theorem grid_middle (y j a b g L : ℝ) :
  L*(j-1+y)^2 - (2*(j-1+y)*a-b+y^2*g) =
   (L*(j-1)^2-2*(j-1)*a+b)*(1-y)^2 +
   2*(L*j*(j-1)-(2*j-1)*a+b)*y*(1-y) +
   (L*j^2-2*j*a+b-g)*y^2 := by ring

end
#print axioms shifted_entry
#print axioms determinant
#print axioms cap_identity
#print axioms cap
#print axioms parabola
#print axioms grid_middle
end CQC.Selected
