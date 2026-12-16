import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebraic heart of the qubit POVM proof. In particular we check
the sign-sensitive completion with the mixed term, the lower bound
for every h,y without an optimization oracle, and the two determinant
reductions. The real-variable bounds on the resulting sign polynomials
are *separate* finite computations. No interval oracle is used here.
-/
namespace CQC.Planes
noncomputable section
set_option maxHeartbeats 1200000

theorem eliminate (e h y l j D : ℝ) (hd : D ≠ 0) :
    let a := (e+l*h+j*y)/D
    (-(e+l*h+j*y)^2/D) = a^2*D - 2*a*(e+l*h+j*y) := by
  dsimp only
  field_simp
  ring

theorem completion (a h y e l j ν m C d r u g T : ℝ)
    (hm : m ≠ 0) (hT : T ≠ 0) :
    let b := 1+m*(u+C*d^2)
    let H := (1-g)*b+C*r^2*(1+m*u)
    let W := b*e+m*C*d*r*l
    let U := b*(e^2+ν)+m*(b-1)*l^2+b*(1-1/T)*j^2
    b*(1-g+h^2/m+u*h^2+C*(r-d*h)^2+T*y^2+
      a^2*(e^2+m*l^2+j^2+ν)-2*a*(e+l*h+j*y)) =
      H - 2*a*W + a^2*U + (b*h-m*(C*d*r+a*l))^2/m + b*(T*y-a*j)^2/T := by
  dsimp only
  field_simp
  ring

theorem positive_form (a H U W p q m T b : ℝ)
    (hu : 0 < U) (hd : W^2 < H*U) (hm : 0 < m) (ht : 0 < T)
    (hb : 0 < b) :
    0 < H - 2*a*W + a^2*U + p^2/m + b*q^2/T := by
  have hp : 0 < (H - 2*a*W + a^2*U)*U := by
    nlinarith [sq_nonneg (a*U-W)]
  have hv : 0 < H - 2*a*W + a^2*U :=
    pos_of_mul_pos_left hp (le_of_lt hu)
  positivity

theorem polynomial (z d r C u g T l j ν : ℝ) :
    let m := 1-r^2
    let e := z-d*r*l
    let b := 1+m*(u+C*d^2)
    let J := C*r^2*(1+m*u)-g*b
    let H := b+J
    let K := J+C*m
    let L := C*d^2+u*m*(C*d^2*r^4+m*(1+C*r^2))-
               g*(b*d^2*r^2+m^2*(C*d^2+u))
    let W := b*e+m*C*d*r*l
    let U := b*(e^2+ν)+m*(b-1)*l^2+b*(1-1/T)*j^2
    H*U-W^2 = b*(z^2*J - 2*K*d*r*z*l + L*l^2 + H*(1-1/T)*j^2 + H*ν) := by
  dsimp only
  ring

theorem determinant (D R C u g : ℝ) :
    let m := 1-R
    let b := 1+m*(u+C*D)
    let J := C*R*(1+m*u)-g*b
    let H := b+J
    let K := J+C*m
    let L := C*D+u*m*(C*D*R^2+m*(1+C*R))-
               g*(b*D*R+m^2*(C*D+u))
    J*L-D*R*K^2 = m^2*H*(C*R*u-g*(u+C*D)) := by
  dsimp only
  ring

theorem shifted_det (J L H D R K t m w lam : ℝ)
    (h : J*L-D*R*K^2 = m^2*H*w) :
    let W := H*t*m*lam
    let A := t*J+8*W
    let P := L-W
    A*P-D*R*t*K^2 = H*t*m*(m*w+lam*(8*P-t*J)) := by
  dsimp only
  linarith only [congrArg (fun a => t*a) h]

theorem mixed (A B P x l r : ℝ) :
    (r-l)^2*(A-2*B*x+P*x^2) =
    (A-2*B*l+P*l^2)*(r-x)^2 + 2*(A-(l+r)*B+l*r*P)*(r-x)*(x-l) +
      (A-2*B*r+P*r^2)*(x-l)^2 := by ring

theorem scalar_noise (b s δ : ℝ) (hs : 0 ≤ s)
    (hδ : 0 ≤ δ) (hi : δ ≤ 1) :
    δ*(1-b^2+b^2*s) ≤ (2+δ)*b^2*s/3+2*(1-b)*δ := by
  nlinarith [mul_nonneg hδ (sq_nonneg (1-b)),
    mul_nonneg (sub_nonneg.mpr hi) (mul_nonneg (sq_nonneg b) hs)]

end
#print axioms eliminate
#print axioms completion
#print axioms positive_form
#print axioms polynomial
#print axioms determinant
#print axioms shifted_det
#print axioms mixed
#print axioms scalar_noise
end CQC.Planes
