import THG.Gradient
import THG.Rigid

/-! The sharp norm and the necessary equality conditions in physical units. -/
noncomputable section
set_option maxHeartbeats 3200000
open scoped RealInnerProductSpace
namespace THG

/-- The worst case is a maximum already on the line. -/
theorem sharp_line {μ L h R : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) (hL : 0 < L)
    (hh : 0 ≤ h) (hh2 : h ≤ 2) (hR : 0 ≤ R) (n : ℕ) :
    IsGreatest {v : ℝ | ∃ (f g : ℝ → ℝ) (s x : ℝ),
      SmoothSC μ L f g ∧ (∀ y, f s ≤ f y) ∧ ‖x-s‖ ≤ R ∧
      ‖g (run (h/L) g x n)‖ = v} (L*R*curve n h (μ/L)) := by
  constructor
  · obtain ⟨f,g,hf,hm,hd,he⟩ := gradient_attained hμ hμL hL hh hh2 hR n
    exact ⟨f,g,0,R,hf,hm,hd,he⟩
  · rintro v ⟨f,g,s,x,hf,hm,hd,rfl⟩
    exact gradient_upper hf hμ hμL hL hh hh2 hm hd n

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem curve_pos {n : ℕ} {κ h : ℝ} (hk : κ < 1) :
    0 < curve n h κ := by
  by_cases he : h = 1
  · subst h
    have hp : 0 < 1-κ*1 := by linarith
    apply lt_of_lt_of_le _ (le_max_left _ _)
    rw [prog_eq hp]
    apply inv_pos.mpr
    unfold a
    linarith [S_nonneg hp n]
  exact lt_of_lt_of_le (pow_pos (abs_pos.mpr (sub_ne_zero.mpr he)) n) (le_max_right _ _)

/-- Every attaining trajectory has the stated two orthogonal gradient modes.
The implication in each strict branch suppresses the inactive mode. -/
theorem gradient_rigidity {μ L h R : ℝ} {n : ℕ} {f : E → ℝ} {g : E → E}
    (hf : SmoothSC μ L f g) (hμ : 0 ≤ μ) (hμL : μ < L) (hL : 0 < L)
    (hh : 0 < h) (hh2 : h < 2) (hR : 0 < R) (hn : 0 < n)
    {s x : E} (hmin : ∀ y, f s ≤ f y) (hx : ‖x-s‖ ≤ R)
    (att : ‖g (run (h/L) g x n)‖ = L*R*curve n h (μ/L)) :
    ‖x-s‖ = R ∧ L • (run (h/L) g x n - s) = g (run (h/L) g x n) ∧
    ∃ u v : E, ⟪u,v⟫ = 0 ∧
      (∀ i ≤ n, g (run (h/L) g x i) = (1-μ/L*h)^i • u + (1-h)^i • v) ∧
      (|h-1|^n < prog (1-μ/L*h) (h-1) n → v = 0) ∧
      (prog (1-μ/L*h) (h-1) n < |h-1|^n → u = 0) := by
  let X := run (h/L) g x
  let Y := fun i => X i-s
  have hk : μ/L < 1 := (div_lt_one hL).mpr hμL
  have hd : ‖x-s‖ = R := by
    have upper0 := gradient_upper hf hμ hμL.le hL hh.le hh2.le hmin
      (le_refl ‖x-s‖) n
    have he := le_of_mul_le_mul_right (att.ge.trans upper0) (curve_pos hk)
    exact le_antisymm hx (le_of_mul_le_mul_left he hL)
  have gs := stationary hf.curv hL hmin
  have hp : 1-μ/L*h ≤ 1 := sub_le_self _ (by positivity)
  have hb : 0 < 1-μ/L*h+(h-1) := by linarith [mul_lt_mul_of_pos_right hk hh]
  have hy : ∀ i, Y (i+1) = Y i-(h/L) • g (Y i+s) := by
    intro i
    unfold Y
    rw [show X (i+1) = X i-(h/L) • g (X i) from rfl,sub_add_cancel,sub_right_comm]
  have hy0 : ‖Y 0‖ = R := hd
  have he : ‖(h/L) • g (Y n+s)‖ =
      rate (1-μ/L*h) (h-1) n*((1+(h-1))*‖Y 0‖) := by
    rw [show Y n+s = run (h/L) g x n by simp [Y,X],norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hh hL),att,hy0]
    unfold curve
    field_simp
    ring
  obtain ⟨xt,u,v,ortho,rep,slowOnly,fastOnly⟩ :=
    unit_rigidity hn hp hb (by linarith) (rescale hf.curv hL hh s)
      (by simp) (by simp [gs]) Y hy (hy0.symm ▸ hR) he
  have inv : (L/h)*(h/L) = 1 := by field_simp
  have back : ∀ i, (L/h) • ((h/L) • g (Y i+s)) = g (run (h/L) g x i) := by
    intro i
    rw [smul_smul,inv,one_smul]
    simp [Y,X]
  refine ⟨hd,?_,(L/h) • u,(L/h) • v,?_,?_,?_,?_⟩
  · rw [← back n,← xt,smul_smul,show L/h*(1+(h-1))=L by field_simp; ring]
  · rw [real_inner_smul_left,real_inner_smul_right,ortho]
    ring
  · intro i hi
    rw [← back i,rep i hi,show 1-h=-(h-1) by ring]
    module
  · intro hs
    rw [slowOnly hs,smul_zero]
  · intro hs
    rw [fastOnly hs,smul_zero]

end THG
