import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A rational supporting plane with a quadratic remainder for the entropy
integrand. B is unrestricted subject to the endpoint constraint and can
lie outside [-1,1]. Q may be negative. No integration is assumed.
-/
namespace CQC.Bias
noncomputable section

def r (a p c : ℝ) := 1-a^2-2*p+c*p^2
def t (a b _p q c : ℝ) := r b q c+(a+b)^2
def detM (a b p q c : ℝ) :=
  (1-a^2-c*p*q)^2 - c*p^2*t a b p q c

theorem det_identity (a b p q c : ℝ) :
    let L := 1-a^2
    let H := L-p
    H*(detM a b p q c - (r a p c)^2) =
      p*L*(r a p c+(1-c)*L)+H*(r a p c)*p*(2-c*p)+
        c*p*((H*b-p*a)^2+H^2*(1-b^2-2*q)) := by
  dsimp [detM,t,r]
  ring

theorem det_lower (a b p q c : ℝ) (hp : 0 ≤ p)
    (h : 0 < 1-a^2-2*p) (g : 0 ≤ 1-b^2-2*q)
    (hc : 0 ≤ c) (k : c ≤ 1) :
    (r a p c)^2 ≤ detM a b p q c := by
  have hL : 0 < 1-a^2 := by linarith
  have hH : 0 < 1-a^2-p := by linarith
  have hR : 0 < r a p c := add_pos_of_pos_of_nonneg h (by positivity)
  have hck : 0 ≤ 1-c := by linarith
  have hcp : 0 ≤ 2-c*p := by nlinarith [sq_nonneg a, mul_nonneg hck hp]
  have hz : 0 ≤ (1-a^2-p)*(detM a b p q c - (r a p c)^2) := by
    rw [det_identity]
    positivity
  nlinarith

theorem tangent_identity (a b p q c : ℝ)
    (hr : r a p c ≠ 0) (hs : r b q c ≠ 0) :
    t a b p q c * ((r a p c)^2*r b q c) *
     (q^2/r b q c - p^2/r a p c -
      (2*a*p^2*(b-a)+2*p*(1-a^2-p)*(q-p))/(r a p c)^2) =
     ((1-a^2-c*p*q)*(a+b)*(q-p)+p*t a b p q c*(b-a))^2 +
       r b q c * detM a b p q c * (q-p)^2 := by
  field_simp
  unfold detM t r
  ring

theorem support (a b p q c : ℝ) (hp : 0 ≤ p)
    (h : 0 < 1-a^2-2*p) (g : 0 < 1-b^2-2*q) (hc : 0 ≤ c) (k : c ≤ 1) :
    (q-p)^2 / t a b p q c ≤
       q^2/r b q c - p^2/r a p c -
        (2*a*p^2*(b-a)+2*p*(1-a^2-p)*(q-p))/(r a p c)^2 := by
  have hr : 0 < r a p c := add_pos_of_pos_of_nonneg h (by positivity)
  have hs : 0 < r b q c := add_pos_of_pos_of_nonneg g (by positivity)
  have ht : 0 < t a b p q c := add_pos_of_pos_of_nonneg hs (sq_nonneg _)
  have hD := det_lower a b p q c hp h g.le hc k
  apply (mul_le_mul_iff_right₀ (show 0 < t a b p q c * ((r a p c)^2*r b q c)
      by positivity)).mp
  rw [tangent_identity a b p q c hr.ne' hs.ne']
  calc
    _ = r b q c * (r a p c)^2 * (q-p)^2 := by field_simp
    _ ≤ r b q c * detM a b p q c * (q-p)^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD hs.le) (sq_nonneg _)
    _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)

end
#print axioms det_identity
#print axioms det_lower
#print axioms tangent_identity
#print axioms support
end CQC.Bias
