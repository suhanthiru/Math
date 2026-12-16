import THG.Cuts

/-! Quantitative version of the two-mode lemma, without a dimension bound.
Here Fwd is the unit-step interpolation slack times p+r. -/
noncomputable section
set_option maxHeartbeats 4500000
open scoped RealInnerProductSpace
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem project_pair {ε : ℝ} (he : 0 ≤ ε)
    {u v : E} (h : |⟪u,v⟫| ≤ ε^2) :
    ∃ a b : E, ⟪a,b⟫ = 0 ∧ ‖u-a‖+‖v-b‖ ≤ ε := by
  by_cases h0 : ‖u‖ ≤ ε
  · exact ⟨0,v,by simp,by simpa using h0⟩
  have nu : 0 < ‖u‖ := he.trans_lt (lt_of_not_ge h0)
  let c := ⟪u,v⟫ / ‖u‖^2
  refine ⟨u,v-c • u,?_,?_⟩
  · rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    unfold c
    field_simp
    ring
  · rw [sub_self,norm_zero,zero_add,sub_sub_cancel,norm_smul,Real.norm_eq_abs]
    unfold c
    rw [abs_div,abs_of_pos (pow_pos nu 2)]
    have up := h.trans (show ε^2 ≤ ε*‖u‖ by
      rw [sq]; exact mul_le_mul_of_nonneg_left (le_of_not_ge h0) he)
    calc
      _ = |⟪u,v⟫|/‖u‖ := by field_simp
      _ ≤ ε := (div_le_iff₀ nu).mpr up

private theorem rect (p r : ℝ) (x g : ℕ → E) (f : ℕ → ℝ)
    (step : ∀ i, x (i+1) = x i - g i) (i j : ℕ) :
    2*⟪r • g i+g (i+1),p • g j-g (j+1)⟫ =
      Fwd p r x g f i (j+1) + Fwd p r x g f (i+1) j -
      Fwd p r x g f i j - Fwd p r x g f (i+1) (j+1) := by
  rw [← step_V r (x i),← step_U p (x j),← step i,← step j]
  have u : U p (x j) (x (j+1)) (g j) (g (j+1)) =
      U p (x (i+1)) (x (j+1)) (g (i+1)) (g (j+1)) -
      U p (x (i+1)) (x j) (g (i+1)) (g j) := by unfold U; module
  rw [u,inner_sub_right]
  unfold Fwd
  linarith only [split_I p r (x i) (x (i+1)) (x j) (g i) (g (i+1)) (g j)
    (f i) (f (i+1)) (f j), split_I p r (x i) (x (i+1)) (x (j+1))
    (g i) (g (i+1)) (g (j+1)) (f i) (f (i+1)) (f (j+1))]

private theorem propagate {s ε : ℝ} {n : ℕ} (hs : |s| ≤ 1)
    {v : ℕ → E} (hd : ∀ i, i+1 < n → ‖v (i+1)-s • v i‖ ≤ 2*ε) :
    ∀ i < n, ‖v i-s^i • v 0‖ ≤ 2*(i:ℝ)*ε := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have eq : v (i+1)-s^(i+1) • v 0 =
        (v (i+1)-s • v i) + s • (v i-s^i • v 0) := by rw [pow_succ']; module
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_eq_abs]
    have adj := (mul_le_of_le_one_left (norm_nonneg (v i-s^i • v 0)) hs).trans (ih (by omega))
    push_cast
    linarith only [adj,hd i hi]

/-- If every directed interpolation slack is small, the gradients are
uniformly close to an orthogonal sum of two exact geometric modes. -/
theorem near_modes {p r ε : ℝ} {n : ℕ} (hn : 0 < n)
    (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (he : 0 ≤ ε)
    {x g : ℕ → E} {f : ℕ → ℝ} (step : ∀ i, x (i+1) = x i - g i)
    (sat : ∀ i j, i ≤ n → j ≤ n → 0 ≤ Fwd p r x g f i j ∧ Fwd p r x g f i j ≤ ε^2) :
    ∃ a b : E, ⟪a,b⟫ = 0 ∧
      ∀ i ≤ n, ‖g i-(p^i • a+(-r)^i • b)‖ ≤ (2*(i:ℝ)+1/(p+r))*ε := by
  let v := fun i => r • g i+g (i+1)
  let u := fun i => p • g i-g (i+1)
  have hb : 0 < p+r := by positivity
  have cross : ∀ i j, i < n → j < n → |⟪v i,u j⟫| ≤ ε^2 := by
    intro i j hi hj
    have eq : 2*⟪v i,u j⟫ = _ := rect p r x g f step i j
    have a := sat i j hi.le hj.le
    have b := sat (i+1) j hi hj.le
    have c := sat i (j+1) hi.le hj
    have d := sat (i+1) (j+1) hi hj
    rw [abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,eq]
  have neg (i : ℕ) : u (i+1)-(-r) • u i = -(v (i+1)-p • v i) := by
    unfold u v
    module
  have small : ∀ i, i+1 < n → ‖v (i+1)-p • v i‖ ≤ 2*ε := by
    intro i hi
    have mixed : ⟪v (i+1)-p • v i,u (i+1)-(-r) • u i⟫ =
        -‖v (i+1)-p • v i‖^2 := by
      rw [neg i,inner_neg_right,real_inner_self_eq_norm_sq]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right] at mixed
    have lo (j k : ℕ) (hj : j < n) (hk : k < n) := (abs_le.mp (cross j k hj hk)).1
    have up (j k : ℕ) (hj : j < n) (hk : k < n) := (abs_le.mp (cross j k hj hk)).2
    have h0 : i < n := by omega
    have pp : p*r ≤ 1 := mul_le_one₀ hp1 hr.le hr1
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*ε)).mp
    linarith only [mixed,lo _ _ hi hi,mul_le_mul_of_nonneg_left (lo _ _ hi h0) hr.le,
      mul_le_mul_of_nonneg_left (up _ _ h0 hi) hp.le,
      mul_le_mul_of_nonneg_left (up _ _ h0 h0) (mul_pos hp hr).le,
      mul_le_mul_of_nonneg_right hp1 (sq_nonneg ε),
      mul_le_mul_of_nonneg_right hr1 (sq_nonneg ε),
      mul_le_mul_of_nonneg_right pp (sq_nonneg ε)]
  have pv : |p| ≤ 1 := by rwa [abs_of_pos hp]
  have ru : |-r| ≤ 1 := by rwa [abs_neg,abs_of_pos hr]
  have tv := propagate (v := v) pv small
  have tu := propagate (v := u) (n := n) ru (fun i hi => by
    rw [neg i,norm_neg]; exact small i hi)
  have close : ∀ i ≤ n, ‖(p+r) • g i-(p^i • v 0+(-r)^i • u 0)‖ ≤
      (p+r)*(2*(i:ℝ)*ε) := by
    intro i hi
    cases i with
    | zero =>
      have e : (p+r) • g 0 = v 0+u 0 := by unfold v u; module
      simp [e]
    | succ i =>
      have e : (p+r) • g (i+1)-(p^(i+1) • v 0+(-r)^(i+1) • u 0) =
          p • (v i-p^i • v 0)+(-r) • (u i-(-r)^i • u 0) := by
        rw [pow_succ',pow_succ' (-r)]
        unfold v u
        module
      rw [e]
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,
        abs_of_pos hp,abs_of_pos hr]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left (tv i hi) hp.le,
        mul_le_mul_of_nonneg_left (tu i hi) hr.le,mul_nonneg hb.le he]
  obtain ⟨a,b,ab,dist⟩ := project_pair he (cross 0 0 hn hn)
  refine ⟨(p+r)⁻¹ • a,(p+r)⁻¹ • b,?_,?_⟩
  · rw [real_inner_smul_left,real_inner_smul_right,ab]; ring
  intro i hi
  apply le_of_mul_le_mul_left _ hb
  have e : (p+r) • (g i-(p^i • (p+r)⁻¹ • a+(-r)^i • (p+r)⁻¹ • b)) =
      ((p+r) • g i-(p^i • v 0+(-r)^i • u 0)) +
        (p^i • (v 0-a) + (-r)^i • (u 0-b)) := by
    rw [smul_sub,smul_add,smul_comm (p+r) (p^i),smul_inv_smul₀ hb.ne',
      smul_comm (p+r) ((-r)^i),smul_inv_smul₀ hb.ne']
    module
  have scale (z : E) : (p+r)*‖z‖ = ‖(p+r) • z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb]
  rw [scale,e]
  apply (norm_add_le _ _).trans
  have pairs : ‖p^i • (v 0-a) + (-r)^i • (u 0-b)‖ ≤ ε := by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow,abs_pow]
    exact (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) pv))
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ru))).trans dist
  apply (add_le_add (close i hi) pairs).trans
  field_simp
  exact le_of_eq (by ring)

end THG
