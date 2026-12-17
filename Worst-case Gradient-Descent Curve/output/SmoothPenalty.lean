import Mathlib.Analysis.Convex.Strong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
The arithmetic of the smooth-penalty terminal region. Independent of the
submitted Lean project. The region-to-trajectory equivalence also uses the
analytical argument in the supplement. Here m is reciprocal smoothness.
-/
noncomputable section
namespace Penalty
set_option maxHeartbeats 2000000

def Region (β m a R s G : ℝ) : Prop :=
  0 ≤ s ∧ ∃ z : ℝ, 0 ≤ z ∧ z+(a+m)*s ≤ R ∧ β*z ≤ (1-β*m)*s ∧
  2*(1-β*m)*G = (1-β*m)*m*s^2 + 2*(1-β*m)*s*z - β*z^2

def D (β m a : ℝ) : ℝ := 2*a+m+β*a^2

variable {β m a R s G : ℝ}

theorem square (β m a s z G : ℝ)
    (h : 2*(1-β*m)*G = (1-β*m)*m*s^2 + 2*(1-β*m)*s*z - β*z^2) :
    (1-β*m)*((z+(a+m)*s)^2 - 2*D β m a*G) =
        ((1+β*a)*z-a*(1-β*m)*s)^2 := by
  unfold D
  linear_combination -(2*a+m+β*a^2) * h

theorem upper (hb : 0 ≤ β) (hm : 0 ≤ m) (ha : 0 < a)
    (ht : 0 < 1-β*m) (h : Region β m a R s G) :
    G ≤ R^2/(2*D β m a) := by
  obtain ⟨hs,z,hz,cap,_,eq⟩ := h
  have hd : 0 < D β m a := by unfold D; positivity
  have hsq := pow_le_pow_left₀ (show 0 ≤ z+(a+m)*s by positivity) cap 2
  have pos := sq_nonneg ((1+β*a)*z-a*(1-β*m)*s)
  rw [← square β m a s z G eq] at pos
  apply (le_div_iff₀ (by positivity : 0 < 2*D β m a)).mpr
  linarith only [hsq,nonneg_of_mul_nonneg_right pos ht]

theorem equality (hb : 0 ≤ β) (hm : 0 ≤ m) (ha : 0 < a)
    (ht : 0 < 1-β*m) (hr : 0 ≤ R) :
    Region β m a R ((1+β*a)*(R/D β m a)) (R^2/(2*D β m a)) := by
  have hd : 0 < D β m a := by unfold D; positivity
  refine ⟨by positivity,a*(1-β*m)*(R/D β m a),by positivity,?_,?_,?_⟩
  · apply le_of_eq
    field_simp
    unfold D
    ring
  · have hr' : 0 ≤ (1-β*m)*(R/D β m a) := by positivity
    linarith only [hr']
  · field_simp
    unfold D
    ring

theorem scalar_max (hb : 0 ≤ β) (hm : 0 ≤ m) (ha : 0 < a)
    (ht : 0 < 1-β*m) (hr : 0 ≤ R) :
    IsGreatest {G : ℝ | ∃ s, Region β m a R s G} (R^2/(2*D β m a)) := by
  refine ⟨⟨_,equality hb hm ha ht hr⟩,?_⟩
  rintro G ⟨s,h⟩
  exact upper hb hm ha ht h

/-- Raw residual s and gap G correspond to gradient and value in
the envelope, normalized to have smoothness one. -/
theorem coordinates {z : ℝ} (hm : 0 ≤ m) (ht : 0 < 1-β*m) :
    (let q := (1+m)*s
     let φ := (1+m)*(G+s^2/2)
     let k := (1+m)*β/(1-β*m)
     let A := (a+m)/(1+m)
     0 ≤ q ∧ 0 ≤ z ∧ z+A*q ≤ R ∧ k*z ≤ q ∧ 2*φ = q^2+2*q*z-k*z^2)
      ↔ (0 ≤ s ∧ 0 ≤ z ∧ z+(a+m)*s ≤ R ∧ β*z ≤ (1-β*m)*s ∧
         2*(1-β*m)*G = (1-β*m)*m*s^2 + 2*(1-β*m)*s*z - β*z^2) := by
  have hp : 0 < 1+m := by positivity
  dsimp only
  have nonneg : 0 ≤ (1+m)*s ↔ 0 ≤ s :=
    ⟨fun u => nonneg_of_mul_nonneg_right u hp, mul_nonneg hp.le⟩
  refine and_congr nonneg (and_congr Iff.rfl ?_)
  have cap : (a+m)/(1+m)*((1+m)*s)=(a+m)*s := by field_simp
  rw [cap]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [div_mul_eq_mul_div, div_le_iff₀ ht, mul_assoc (1+m) β z,
      show (1+m)*s*(1-β*m)=(1+m)*((1-β*m)*s) by ring]
    exact ⟨fun u => le_of_mul_le_mul_left u hp,fun u => mul_le_mul_of_nonneg_left u hp.le⟩
  · have fact : 2*((1+m)*(G+s^2/2)) -
        (((1+m)*s)^2 + 2*((1+m)*s)*z - (1+m)*β/(1-β*m)*z^2) =
        (1+m)/(1-β*m)*(2*(1-β*m)*G -
          ((1-β*m)*m*s^2 + 2*(1-β*m)*s*z - β*z^2)) := by
      have cancel (x : ℝ) : (1-β*m)*(x/(1-β*m)) = x := by
        rw [mul_comm,div_mul_cancel₀ _ ht.ne']
      apply mul_left_cancel₀ ht.ne'
      rw [mul_sub (1-β*m),mul_sub (1-β*m),
        ← mul_assoc (1-β*m) ((1+m)*β/(1-β*m)) (z^2),
        ← mul_assoc (1-β*m) ((1+m)/(1-β*m)),cancel,cancel]
      ring
    constructor
    · intro hg
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp ?_).resolve_left (div_pos hp ht).ne'
      rw [← fact,hg,sub_self]
    · intro hv
      apply sub_eq_zero.mp
      rw [fact,hv,sub_self,mul_zero]

#print axioms Penalty.square
#print axioms Penalty.scalar_max
#print axioms Penalty.coordinates
end Penalty
