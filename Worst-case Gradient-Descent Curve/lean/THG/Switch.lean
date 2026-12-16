import THG.Conjecture

/-! The unique optimum, including the smooth convex limit. -/
noncomputable section
set_option maxHeartbeats 2400000
namespace THG

theorem S_anti {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (n : ℕ) : S q n ≤ S p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hq := hp.trans_le hpq
    rw [S,S]
    exact (div_le_div_of_nonneg_right (add_le_add_left ih 1) hq.le).trans
      (div_le_div_of_nonneg_left (by linarith [S_nonneg hp n]) hp hpq)

theorem prog_strict {κ h H : ℝ} {n : ℕ} (hn : 0 < n) (hk : 0 ≤ κ)
    (hh : 0 ≤ h) (hlt : h < H) (hp : 0 < 1-κ*H) :
    prog (1-κ*H) (H-1) n < prog (1-κ*h) (h-1) n := by
  have hl : 1-κ*H ≤ 1-κ*h := by linarith [mul_le_mul_of_nonneg_left hlt.le hk]
  have hp' := hp.trans_le hl
  rw [prog_eq hp,prog_eq hp']
  refine (inv_lt_inv₀ ?_ ?_).mpr ?_
  · exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (by linarith) (S_nonneg hp _))
  · exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (by linarith) (S_nonneg hp' _))
  · unfold a
    rw [show 1+(H-1)=H by ring,show 1+(h-1)=h by ring]
    exact add_lt_add_left ((mul_le_mul_of_nonneg_left (S_anti hp hl n) hh).trans_lt
      (mul_lt_mul_of_pos_right hlt (S_pos hp hn))) _

theorem switch_exists {n : ℕ} {κ : ℝ} (hn : 0 < n) (hk : 0 ≤ κ) (hk1 : κ < 1) :
    ∃ H, 1 < H ∧ H < 2/(1+κ) ∧ Balanced (1-κ*H) (H-1) n := by
  let b := (1-κ)/(1+κ)
  have hb : 0 < b := div_pos (sub_pos.mpr hk1) (by positivity)
  have hb1 : b ≤ 1 := (div_le_one (by positivity : 0 < 1+κ)).mpr (by linarith)
  let p := fun r : ℝ => 1-κ*(1+r)
  have diag : p b = b := by
    unfold p b
    field_simp
    ring
  have ppos : ∀ r ∈ Set.Icc (0:ℝ) b, 0 < p r := by
    intro r hr
    have up : p b ≤ p r := by unfold p; linarith [mul_le_mul_of_nonneg_left hr.2 hk]
    rw [diag] at up
    exact hb.trans_le up
  have cs (j : ℕ) : ContinuousOn (fun r => S (p r) j) (Set.Icc (0:ℝ) b) := by
    induction j with
    | zero => simp only [S]; exact continuousOn_const
    | succ j ih =>
      simp only [S]
      exact (continuousOn_const.add ih).div (by unfold p; fun_prop)
        (fun r hr => (ppos r hr).ne')
  let F := fun r => r^n*a (p r) r n
  have cF : ContinuousOn F (Set.Icc (0:ℝ) b) := by
    exact (continuousOn_id.pow n).mul
      (continuousOn_const.add ((continuousOn_const.add continuousOn_id).mul (cs n)))
  have left : F 0 < 1 := by simp [F,zero_pow hn.ne']
  have right : 1 < F b := by unfold F; rw [diag]; exact diagonal hb hn
  obtain ⟨r,⟨hr,hrb⟩,e⟩ := intermediate_value_Icc hb.le cF
    (show (1:ℝ) ∈ Set.Icc (F 0) (F b) from ⟨left.le,right.le⟩)
  have h0 := hr.lt_of_ne (by intro eq; rw [← eq] at e; linarith)
  have h1 := hrb.lt_of_ne (by intro eq; rw [eq] at e; linarith)
  have rp : r < p r := h1.trans_le (by
    rw [← diag]
    change 1-κ*(1+b) ≤ 1-κ*(1+r)
    linarith [mul_le_mul_of_nonneg_left hrb hk])
  have top : 1+b=2/(1+κ) := by unfold b; field_simp; ring
  refine ⟨1+r,by linarith,by linarith,?_⟩
  rw [show 1+r-1=r by ring]
  refine ⟨hn,h0,h1.trans_le hb1,rp,?_⟩
  rw [t,inv_pow,inv_eq_one_div,eq_div_iff (pow_ne_zero _ h0.ne'),mul_comm]
  exact e

/-- For kappa < 1 the balanced step uniquely minimizes the curve.
The claim comparing values of the formula extends to all nonnegative steps,
using only the quadratic branch for competitors larger than H. -/
theorem optimum {n : ℕ} {κ : ℝ} (hn : 0 < n) (hk : 0 ≤ κ) (hk1 : κ < 1) :
    ∃ H, 1 < H ∧ H < 2/(1+κ) ∧ Balanced (1-κ*H) (H-1) n ∧
      curve n H κ = (H-1)^n ∧
      ∀ h : ℝ, 0 ≤ h → h ≠ H → curve n H κ < curve n h κ := by
  obtain ⟨H,h1,h2,bal⟩ := switch_exists hn hk hk1
  have pr : prog (1-κ*H) (H-1) n = (H-1)^n := by
    rw [prog_eq bal.p0,bal.eqn,t,inv_pow,inv_inv]
  have eq : curve n H κ = (H-1)^n := by
    unfold curve rate
    rw [pr,abs_of_pos bal.r0,max_self]
  refine ⟨H,h1,h2,bal,eq,?_⟩
  intro h hh hne
  rw [eq]
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · rw [← pr]
    exact (prog_strict hn hk hh hlt bal.p0).trans_le (le_max_left _ _)
  · have hg : 0 < h-1 := by linarith
    apply lt_of_lt_of_le _ (le_max_right _ _)
    rw [abs_of_pos hg]
    exact pow_lt_pow_left₀ (by linarith) bal.r0.le hn.ne'

end THG
