import THG.Moreau

/-! Attainment of the proximal rates by soft thresholding and the singleton domain. -/
noncomputable section
set_option maxHeartbeats 3300000
namespace THG

def penalty (β τ x : ℝ) := β*x^2/2+τ*|x|
def soft (β τ x : ℝ) := (x-clip τ x)/(1+β)

theorem penalty_strong {β τ : ℝ} (ht : 0 ≤ τ) :
    StrongOn β Set.univ (penalty β τ) := by
  intro x _ y _ s hs hs1
  have tri : |x+s*(y-x)| ≤ (1-s)*|x|+s*|y| := by
    rw [show x+s*(y-x) = (1-s)*x+s*y by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg (sub_nonneg.mpr hs1)]
  refine ⟨Set.mem_univ _,?_⟩
  simp only [penalty,smul_eq_mul,Real.norm_eq_abs,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left tri ht]

theorem penalty_min {β τ : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ τ) :
    ∀ y ∈ Set.univ, penalty β τ 0 ≤ penalty β τ y := by
  intro y _
  simp [penalty]
  positivity

theorem soft_saturates {β τ : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ τ) (y : ℝ) :
    τ*|soft β τ y| = clip τ y*soft β τ y := by
  have den : 0 < 1+β := by linarith
  rcases le_total y (-τ) with hy|hy
  · have e : clip τ y = -τ := max_eq_left ((min_le_left _ _).trans hy)
    have hs : soft β τ y ≤ 0 := by
      unfold soft
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) den.le
    rw [e,abs_of_nonpos hs]
    ring
  rcases le_total y τ with hu|hu
  · have e : clip τ y = y := by rw [clip,min_eq_left hu,max_eq_right hy]
    simp [soft,e]
  · have e : clip τ y = τ := by rw [clip,min_eq_right hu,max_eq_right (by linarith)]
    have hs : 0 ≤ soft β τ y := by
      unfold soft
      rw [e]
      exact div_nonneg (sub_nonneg.mpr hu) den.le
    rw [e,abs_of_nonneg hs]

theorem soft_prox {β τ : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ τ) :
    Prox Set.univ (penalty β τ) (soft β τ) := by
  intro y
  have den : 0 < 1+β := by linarith
  have relation : (1+β)*soft β τ y = y-clip τ y := mul_div_cancel₀ _ den.ne'
  obtain ⟨lo,hi⟩ := clip_range ht y
  have sat := soft_saturates hb ht y
  refine ⟨Set.mem_univ _,?_⟩
  intro u _
  have upper : clip τ y*u ≤ τ*|u| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨lo,hi⟩) (abs_nonneg _)
  simp only [penalty,Real.norm_eq_abs,sq_abs]
  linarith only [sat,upper,mul_nonneg den.le (sq_nonneg (u-soft β τ y)),
    congrArg (fun z => z*(u-soft β τ y)) relation]

theorem soft_residual {β τ : ℝ} (hb : 0 ≤ β) :
    residual (soft β τ) = dhuber (β/(1+β)) 1 τ := by
  have den : 0 < 1+β := by linarith
  funext y
  unfold residual soft dhuber
  field_simp
  ring

theorem prox_attained {β h R : ℝ} (hb : 0 ≤ β) (hh : 0 ≤ h)
    (hh2 : h ≤ 2) (hR : 0 ≤ R) (n : ℕ) :
    ∃ (C : Set ℝ) (ψ P : ℝ → ℝ), StrongOn β C ψ ∧ Prox C ψ P ∧ 0 ∈ C ∧
      (∀ y ∈ C, ψ 0 ≤ ψ y) ∧ ‖R-0‖ ≤ R ∧
      ‖residual P (run h (residual P) R n)‖ = R*curve n h (β/(1+β)) := by
  have den : 0 < 1+β := by linarith
  have hk : β/(1+β) < 1 := (div_lt_one den).mpr (by linarith)
  have hd : ‖R-0‖ ≤ R := by simp [Real.norm_eq_abs,abs_of_nonneg hR]
  unfold curve rate
  by_cases osc : prog (1-β/(1+β)*h) (h-1) n ≤ |h-1|^n
  · rw [max_eq_right osc]
    refine ⟨{0},fun _ => 0,fun _ => 0,?_,?_,by simp,by simp,hd,?_⟩
    · intro x hx y hy s _ _
      simp only [Set.mem_singleton_iff] at hx hy
      simp [hx,hy]
    · intro y
      simp
    · have e : residual (fun _ : ℝ => 0) = dquad 1 := by funext x; simp [residual,dquad]
      rw [e]
      simpa only [one_mul,div_one] using quad_final zero_lt_one hR h n
  · have p0 : 0 < 1-β/(1+β)*h := by
      by_contra! hp
      exact osc (prog_le_osc hp (by linarith [mul_le_mul_of_nonneg_right hk.le hh])
        (by linarith) n)
    obtain ⟨τ,ht,he⟩ := huber_final (μ := β/(1+β)) zero_lt_one hR hh
      (by simpa only [div_one] using p0) n
    refine ⟨Set.univ,penalty β τ,soft β τ,penalty_strong ht,soft_prox hb ht,Set.mem_univ _,
      penalty_min hb ht,hd,?_⟩
    rw [soft_residual hb,max_eq_left (le_of_not_ge osc)]
    simpa only [div_one,one_mul] using he

theorem penalty_envelope {β τ : ℝ} (hb : 0 ≤ β) (ht : 0 ≤ τ) (x : ℝ) :
    envF (penalty β τ) (soft β τ) x = huber (β/(1+β)) 1 τ x := by
  have den : 0 < 1+β := by linarith
  rw [envF,penalty,soft_saturates hb ht,Real.norm_eq_abs,sq_abs,huber,soft]
  field_simp
  ring

end THG
