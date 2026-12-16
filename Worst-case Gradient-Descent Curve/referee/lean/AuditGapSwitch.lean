import AuditGap
import THG.Switch

/-! Parametric scope of the one-step comparison. On 0 ≤ h ≤ 2 the
one-update proximal gap switch is strictly after the gradient switch. -/
noncomputable section
set_option maxHeartbeats 3400000
open THG
namespace Referee.Gap

variable {A g h : ℝ}

def coord (A h : ℝ) := A*(h-1)/h
def score (A t : ℝ) := 2*t*(C A-t)^2-A*C A

theorem factored (A h : ℝ) :
    Z A h = (A+h*(3-h)/2)*(2*(h-1)*A-h) + h^2*(h-1)/2 := by
  unfold Z
  ring

theorem small (hA : 1 ≤ A) (h1 : 1 < h) (h2 : h ≤ 2) (z : Z A h ≤ 0) :
    2*(h-1)*A < h := by
  by_contra! he
  have hp : 0 < A+h*(3-h)/2 := by nlinarith
  have strict : 0 < h^2*(h-1)/2 := by
    have := sub_pos.mpr h1
    have : 0 < h := by linarith
    positivity
  rw [factored] at z
  linarith only [strict,z,mul_nonneg hp.le (sub_nonneg.mpr he)]

theorem monotone_score (hA : 1 ≤ A) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hv : v ≤ 1/2) : score A u < score A v := by
  have eq : score A v-score A u =
      2*(v-u)*(C A*(C A-2*(u+v))+u^2+u*v+v^2) := by unfold score; ring
  have hc : 0 < C A := by unfold C; linarith
  have hl : 0 ≤ C A-2*(u+v) := by unfold C; linarith
  have hv0 := hu.trans_lt huv
  have := sub_pos.mpr huv
  apply sub_pos.mp
  rw [eq]
  positivity

theorem comparison (hA : 1 ≤ A) (h1 : 1 < g) (hlt : g < h)
    (h2 : h ≤ 2) (z : Z A h ≤ 0) :
    score A (coord A g) < score A (coord A h) := by
  have hg : 0 < g := by linarith
  have hh := hg.trans hlt
  have ha : 0 < A := by linarith
  have hu : 0 ≤ coord A g := div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr h1.le)) hg.le
  have hv : coord A h ≤ 1/2 := (div_le_iff₀ hh).mpr (by
    linarith only [small hA (h1.trans hlt) h2 z])
  have hvu : coord A g < coord A h := (div_lt_div_iff₀ hg hh).mpr (by
    linarith only [mul_lt_mul_of_pos_left hlt ha])
  exact monotone_score hA hu hvu hv

theorem score_eq (A : ℝ) (hh : 0 < h) :
    score A (coord A h) * h^3 = A*Z A h := by
  unfold score coord C Z
  field_simp
  ring

theorem unique_switch (hA : 1 ≤ A) :
    ∃ H : ℝ, 1 < H ∧ H < 2 ∧ Z A H = 0 ∧ 2*(H-1)*A < H ∧
      (∀ h : ℝ, 0 ≤ h → h < H → Z A h < 0) ∧
      (∀ h : ℝ, H < h → h ≤ 2 → 0 < Z A h) := by
  have ha : 0 < A := by linarith
  have lo : Z A 1 < 0 := by unfold Z; nlinarith
  have hi : 0 < Z A 2 := by
    rw [show Z A 2 = 2*A^2 by unfold Z; ring]
    positivity
  have cont : Continuous (Z A) := by unfold Z; fun_prop
  obtain ⟨H,⟨h1,h2⟩,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 2)
    cont.continuousOn (show (0:ℝ) ∈ Set.Icc (Z A 1) (Z A 2) from ⟨lo.le,hi.le⟩)
  have lt : 1 < H := h1.lt_of_ne (by intro hz; rw [hz,he] at lo; linarith)
  have top : H < 2 := h2.lt_of_ne (by intro hz; rw [← hz,he] at hi; linarith)
  have h0 : 0 < H := by linarith
  have zero : score A (coord A H) = 0 := by
    apply mul_right_cancel₀ (pow_pos h0 3).ne'
    rw [score_eq A h0,he,mul_zero,zero_mul]
  refine ⟨H,lt,top,he,small hA lt h2 he.le,?_,?_⟩
  · intro u hu huH
    by_contra! hz
    have p := right_pos hA hu hz
    have e := comparison hA p huH h2 he.le
    rw [zero] at e
    have pos : 0 < u := by linarith
    have neg := mul_neg_of_neg_of_pos e (pow_pos pos 3)
    rw [score_eq A pos] at neg
    exact (mul_nonneg ha.le hz).not_gt neg
  · intro u hH hu
    by_contra! hz
    have e := comparison hA lt hH hu hz
    rw [zero] at e
    have pos := h0.trans hH
    have above := mul_pos e (pow_pos pos 3)
    rw [score_eq A pos] at above
    exact (mul_nonpos_of_nonneg_of_nonpos ha.le hz).not_gt above

theorem after_gradient (hA : 1 ≤ A)
    (cross : Balanced (1-((A-1)/A)*g) (g-1) 1) : Z A g < 0 := by
  have ha : 0 < A := by linarith
  have hr := cross.r0
  have hg : 0 < g := by linarith
  let p := 1-((A-1)/A)*g
  have eq : (g-1)*B A g=c A g := by
    have rel : (g-1)*(p+g)=p := by
      have e : p*a p (g-1) 1 = p+g := by
        have tmp := a_succ cross.p0 (g-1) 0
        rw [a_zero] at tmp
        unfold p
        linarith
      rw [← e,mul_left_comm]
      have st : a p (g-1) 1 = (g-1)⁻¹ := by simpa [t] using cross.eqn
      rw [st,mul_inv_cancel₀ hr.ne',mul_one]
    have ep : A*p = c A g := by unfold c p; field_simp
    have eb : B A g = A*(p+g) := by unfold B; unfold c at ep; linarith only [ep]
    rw [eb,mul_left_comm,rel,ep]
  have same : Z A g = (g-1)*W A g-c A g*B A g := by unfold Z W c B; ring
  rw [same,← eq]
  unfold W B
  linarith only [mul_pos (mul_pos hr ha) (pow_pos hg 2)]

#print axioms Referee.Gap.unique_switch
#print axioms Referee.Gap.after_gradient
end Referee.Gap
