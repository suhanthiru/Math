import THG.Huber
import THG.Conjecture

/-! Sharpness of the two branches in dimension one, including endpoints. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped RealInnerProductSpace
namespace THG

theorem geo_id (p : ℝ) (n : ℕ) : (1-p)*geo p n = 1-p^n := by
  induction n with
  | zero => simp [geo]
  | succ n ih =>
    rw [geo,pow_succ]
    linarith only [ih]

/-- When p is nonpositive, no interpretation as a positive Huber radius is needed. -/
theorem prog_le_osc {p r : ℝ} (hp : p ≤ 0) (hb : 0 ≤ p+r) (hr : r ≤ 1) (n : ℕ) :
    prog p r n ≤ |r|^n := by
  have hpr : |p| ≤ |r| := by
    rw [abs_of_nonpos hp, abs_of_nonneg (by linarith : 0 ≤ r)]
    linarith
  have hp1 : |p| ≤ 1 := by rw [abs_of_nonpos hp]; linarith
  have hs : p^n ≤ |p|^n := by rw [← abs_pow]; exact le_abs_self _
  have hpow : p^n ≤ 1 := hs.trans (pow_le_one₀ (abs_nonneg _) hp1)
  have hgeo : 0 ≤ geo p n := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 1-p by linarith)
    rw [geo_id]
    linarith
  have hden : 1 ≤ p^n+(1+r)*geo p n := by
    linarith only [geo_id p n,mul_nonneg hb hgeo]
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).mpr
  exact (hs.trans (pow_le_pow_left₀ (abs_nonneg _) hpr n)).trans
    (le_mul_of_one_le_right (pow_nonneg (abs_nonneg _) _) hden)

def quad (L x : ℝ) := L*x^2/2
def dquad (L x : ℝ) := L*x

theorem quad_curv {μ L : ℝ} (hm : μ ≤ L) : Curv μ L (quad L) (dquad L) := by
  intro x y
  have he : 2*(quad L x-quad L y-⟪dquad L y,x-y⟫) = L*‖x-y‖^2 := by
    rw [rin, Real.norm_eq_abs,sq_abs]
    unfold quad dquad
    ring
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right hm (sq_nonneg _),le_rfl⟩

theorem quad_final {L R : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (h : ℝ) (n : ℕ) :
    ‖dquad L (run (h/L) (dquad L) R n)‖ = L*R*|h-1|^n := by
  have e : run (h/L) (dquad L) R n = (1-h)^n*R := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      rw [run,ih,smul_eq_mul,dquad,pow_succ]
      field_simp
  rw [e,dquad,Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_pos hL,abs_of_nonneg hR,
    abs_sub_comm]
  ring

theorem huber_path {L R μ h : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hh : 0 ≤ h)
    (hp : 0 < 1-μ/L*h) (n : ℕ) :
    let d := a (1-μ/L*h) (h-1)
    let τ := R/d n
    0 ≤ τ ∧ ∀ i ≤ n, run (h/L) (dhuber μ L τ) R i = τ*d (n-i) := by
  let p := 1-μ/L*h
  let d := fun j => a p (h-1) j
  have hd : ∀ j, 1 ≤ d j := by
    intro j
    unfold d a
    rw [show 1+(h-1)=h by ring]
    exact le_add_of_nonneg_right (mul_nonneg hh (S_nonneg hp _))
  have dn : 0 < d n := zero_lt_one.trans_le (hd n)
  let τ := R/d n
  have ht : 0 ≤ τ := div_nonneg hR dn.le
  let X := run (h/L) (dhuber μ L τ) R
  have path : ∀ i, i ≤ n → X i = τ*d (n-i) := by
    intro i hi
    induction i with
    | zero =>
      change R = R/d n*d (n-0)
      rw [Nat.sub_zero,div_mul_cancel₀ _ dn.ne']
    | succ i ih =>
      set j := n-(i+1)
      have e : X i = τ*d (j+1) := by
        rw [ih (by omega), show n-i = j+1 by omega]
      have outer : τ ≤ X i := by rw [e]; exact le_mul_of_one_le_right ht (hd _)
      have relation : p*d (j+1) = p+(h-1)+d j := a_succ hp (h-1) j
      have step : X (i+1) = X i - (h/L)*dhuber μ L τ (X i) := rfl
      rw [step,huber_outer ht outer,e]
      change _ = τ*d j
      calc
        _ = τ*(p*d (j+1)-(p+(h-1))) := by unfold p; field_simp; ring
        _ = _ := by rw [relation]; ring
  exact ⟨ht,path⟩

theorem huber_final {L R μ h : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hh : 0 ≤ h)
    (hp : 0 < 1-μ/L*h) (n : ℕ) :
    ∃ τ : ℝ, 0 ≤ τ ∧
    ‖dhuber μ L τ (run (h/L) (dhuber μ L τ) R n)‖ = L*R*prog (1-μ/L*h) (h-1) n := by
  let p := 1-μ/L*h
  let d := fun j => a p (h-1) j
  let τ := R/d n
  let X := run (h/L) (dhuber μ L τ) R
  obtain ⟨ht,path⟩ := huber_path hL hR hh hp n
  change 0 ≤ τ at ht
  change ∀ i ≤ n, X i = τ*d (n-i) at path
  have last : X n = τ := by
    rw [path n le_rfl,Nat.sub_self]
    simp [d]
  refine ⟨τ,ht,?_⟩
  change ‖dhuber μ L τ (X n)‖ = _
  rw [last,huber_outer ht le_rfl,show μ*τ+(L-μ)*τ = L*τ by ring,Real.norm_eq_abs,
     abs_of_nonneg (mul_nonneg hL.le ht),prog_eq hp]
  change L*(R/d n) = L*R*(d n)⁻¹
  ring

/-- A one-dimensional objective always attains the upper bound. -/
theorem attained {μ L h R : ℝ}
    (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hL : 0 < L) (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hR : 0 ≤ R) (n : ℕ) :
    ∃ f g : ℝ → ℝ, Curv μ L f g ∧ (∀ y, f 0 ≤ f y) ∧ ‖R-0‖ ≤ R ∧
      ‖g (run (h/L) g R n)‖ = L*R*curve n h (μ/L) := by
  have dist : ‖R-0‖ ≤ R := by simp [Real.norm_eq_abs,abs_of_nonneg hR]
  unfold curve rate
  by_cases hosc : prog (1-μ/L*h) (h-1) n ≤ |h-1|^n
  · rw [max_eq_right hosc]
    refine ⟨quad L,dquad L,quad_curv hμL,?_,dist,quad_final hL hR h n⟩
    intro y
    simp [quad]
    positivity
  · have hq : μ/L ≤ 1 := (div_le_one hL).mpr hμL
    have hp : 0 < 1-μ/L*h := by
      by_contra! he
      exact hosc (prog_le_osc he (by linarith [mul_le_mul_of_nonneg_right hq hh])
        (by linarith) n)
    obtain ⟨τ,ht,hlast⟩ := huber_final hL hR hh hp n
    rw [max_eq_left (le_of_not_ge hosc)]
    exact ⟨huber μ L τ,dhuber μ L τ,huber_curv hμL ht,huber_min hμ hμL ht,dist,hlast⟩

end THG
