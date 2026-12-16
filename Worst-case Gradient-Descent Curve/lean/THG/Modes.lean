import THG.Cuts

/-! Rigidity of fully saturated interpolation data. -/
noncomputable section
set_option maxHeartbeats 2400000
open scoped RealInnerProductSpace
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def slow (p r : ℝ) (g : ℕ → E) := (p+r)⁻¹ • (r • g 0 + g 1)
def fast (p r : ℝ) (g : ℕ → E) := (p+r)⁻¹ • (p • g 0 - g 1)

theorem modes {p r : ℝ} {n : ℕ} (hn : 0 < n) (hb : 0 < p+r)
    {x g : ℕ → E} {f : ℕ → ℝ} (step : ∀ i, x (i+1) = x i - g i)
    (sat : ∀ i j, i ≤ n → j ≤ n → Fwd p r x g f i j = 0) :
    ⟪slow p r g,fast p r g⟫ = 0 ∧
    ∀ i ≤ n, g i = p^i • slow p r g + (-r)^i • fast p r g := by
  let z := zV r x g
  let w := zU p x g
  have orth : ∀ i j, i ≤ n → j ≤ n → ⟪z i-z 0,w 0-w j⟫ = 0 := by
    intro i j hi hj
    have h1 := sat i j hi hj
    have h2 := sat i 0 hi (by omega)
    have h3 := sat 0 j (by omega) hj
    unfold Fwd at h1 h2 h3
    rw [split_I p r (x i) (x 0) (x j) (g i) (g 0) (g j) (f i) (f 0) (f j),
      h2,h3] at h1
    unfold z w
    rw [Vdiff,Udiff]
    linarith only [h1]
  let v := fun i => r • g i + g (i+1)
  let u := fun i => p • g i - g (i+1)
  have opp : ∀ i j, i < n → j < n → ⟪v i,u j⟫ = 0 := by
    intro i j hi hj
    have ev : v i = (z i-z 0)-(z (i+1)-z 0) := by
      rw [sub_sub_sub_cancel_right]
      unfold z
      rw [Vdiff, step i, step_V]
    have eu : u j = (w 0-w (j+1))-(w 0-w j) := by
      rw [sub_sub_sub_cancel_left]
      unfold w
      rw [Udiff, step j, step_U]
    rw [ev,eu,inner_sub_left,inner_sub_right,
      inner_sub_right (z (i+1)-z 0) (w 0-w (j+1)) (w 0-w j),
      orth i (j+1) hi.le hj,orth i j hi.le hj.le,orth (i+1) (j+1) hi hj,
      orth (i+1) j hi hj.le]
    ring
  have recurrence : ∀ j, j+1 < n → v (j+1) = p • v j := by
    intro j hj
    have horth : ⟪v (j+1)-p • v j,u (j+1)+r • u j⟫ = 0 := by
      simp only [inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        opp (j+1) (j+1) hj hj,opp (j+1) j hj (by omega),opp j (j+1) (by omega) hj,
        opp j j (by omega) (by omega)]
      ring
    have e : u (j+1)+r • u j = -(v (j+1)-p • v j) := by
      unfold u v
      module
    rw [e,inner_neg_right,real_inner_self_eq_norm_sq] at horth
    exact sub_eq_zero.mp (by simpa using horth)
  have factor : ∀ j < n, v j = p^j • v 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ i ih => rw [recurrence i hj,ih (by omega),smul_smul,pow_succ,mul_comm]
  have es : (p+r) • slow p r g = v 0 := smul_inv_smul₀ hb.ne' _
  have ef : (p+r) • fast p r g = u 0 := smul_inv_smul₀ hb.ne' _
  constructor
  · change ⟪(p+r)⁻¹ • v 0,(p+r)⁻¹ • u 0⟫ = 0
    rw [real_inner_smul_left,real_inner_smul_right,opp 0 0 hn hn]
    ring
  intro i hi
  induction i with
  | zero =>
    rw [pow_zero,pow_zero,one_smul,one_smul]
    have e : (p+r) • g 0 = (p+r) • (slow p r g+fast p r g) := by
      rw [smul_add,es,ef]
      unfold v u
      module
    simpa only [inv_smul_smul₀ hb.ne'] using congrArg (fun a : E => (p+r)⁻¹ • a) e
  | succ i ih =>
    have e : g (i+1) = v i-r • g i := by unfold v; module
    rw [e,factor i hi,← es,ih (by omega),pow_succ,pow_succ]
    module

end THG
