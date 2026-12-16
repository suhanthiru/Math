import THG.Scalar

/-! Selection of an auxiliary balanced pair via two applications of the
intermediate value theorem.  P is allowed to exceed one. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace THG

def geo (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => geo p j + p^j

def prog (p r : ℝ) (n : ℕ) :=
  p^n/(p^n+(1+r)*geo p n)
def rate (p r : ℝ) (n : ℕ) := max (prog p r n) (|r|^n)

theorem pow_S {p : ℝ} (hp : 0 < p) (n : ℕ) :
    p^n*S p n = geo p n := by
  induction n with
  | zero => simp [geo]
  | succ j ih =>
    rw [geo, pow_succ, mul_assoc, S_succ hp, ← ih]
    ring

theorem prog_eq {p : ℝ} (hp : 0 < p) (r : ℝ) (n : ℕ) :
    prog p r n = (a p r n)⁻¹ := by
  unfold prog a
  rw [← pow_S hp n, show p^n+(1+r)*(p^n*S p n) = p^n*(1+(1+r)*S p n) by ring,
    div_mul_eq_div_div,div_self (pow_ne_zero _ hp.ne'),one_div]

theorem diagonal {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    1 < s^n*a s s n := by
  have H : 1 = s^n*(1+(1-s)*S s n) := by
    rw [S_closed hs,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hs.ne')]
  rw [H]
  apply mul_lt_mul_of_pos_left _ (pow_pos hs n)
  unfold a
  linarith [mul_pos hs (S_pos hs hn)]

theorem balance_up {p s : ℝ} {n : ℕ} (hn : 0 < n)
    (hp : 0 < p) (hp1 : p ≤ 1) (hs : 0 ≤ s) (hsp : s ≤ p)
    (gate : s^n*a p s n ≤ 1) : ∃ R, Balanced p R n ∧ s ≤ R := by
  let f : ℝ → ℝ := fun y => y^n * a p y n
  have hcont : Continuous f := by unfold f a; fun_prop
  have top : 1 < f p := diagonal hp hn
  obtain ⟨R,⟨hR,hpR⟩,e⟩ := intermediate_value_Icc hsp hcont.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f s) (f p) from ⟨gate,top.le⟩)
  have hRp : R < p := hpR.lt_of_ne (by intro he; rw [he] at e; linarith)
  have h0 : 0 < R := (hs.trans hR).lt_of_ne (by
    intro he
    have h : f 0 = 0 := by simp [f,zero_pow hn.ne']
    rw [← he,h] at e
    norm_num at e)
  refine ⟨R,⟨hn,h0,hRp.trans_le hp1,hRp,?_⟩,hR⟩
  rw [t,inv_pow,inv_eq_one_div,eq_div_iff (pow_ne_zero _ h0.ne'),mul_comm]
  exact e

def gs (z : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => z*(1+gs z i)

theorem gs_cont (n : ℕ) : Continuous fun z => gs z n := by
  induction n with
  | zero => simp [gs,continuous_const]
  | succ j ih =>
    simp only [gs]
    exact continuous_id.mul (continuous_const.add ih)

theorem gs_eq (z : ℝ) (n : ℕ) : gs z n = S z⁻¹ n := by
  induction n with
  | zero => rfl
  | succ j ih => rw [gs,S,ih,div_inv_eq_mul,mul_comm]

theorem balance_right {r s : ℝ} {n : ℕ} (hn : 0 < n)
    (hr : 0 < r) (hr1 : r < 1) (hs : r ≤ s)
    (gate : 1 ≤ r^n*a s r n) : ∃ P, Balanced P r n ∧ s ≤ P := by
  let f : ℝ → ℝ := fun z => r^n*(1+(1+r)*gs z n)
  have hcont : Continuous f := by
    exact continuous_const.mul (continuous_const.add (continuous_const.mul (gs_cont n)))
  have lo : f 0 < 1 := by
    have he : gs (0:ℝ) n = 0 := by cases n <;> simp [gs]
    simp only [f,he,mul_zero,add_zero,mul_one]
    exact pow_lt_one₀ hr.le hr1 hn.ne'
  have top : 1 ≤ f s⁻¹ := by simpa [f,gs_eq,a] using gate
  have hs0 := hr.trans_le hs
  obtain ⟨z,⟨hz,hzs⟩,e⟩ := intermediate_value_Icc (inv_pos.mpr hs0).le hcont.continuousOn
    (show (1:ℝ) ∈ Set.Icc (f 0) (f s⁻¹) from ⟨lo.le,top⟩)
  have hz0 : 0 < z := hz.lt_of_ne (by intro he; rw [← he] at e; linarith)
  have hsP : s ≤ z⁻¹ := by
    simpa only [one_div,inv_inv] using (one_div_le_one_div_of_le hz0 hzs)
  have he : r^n*a z⁻¹ r n = 1 := by simpa [f,gs_eq,a] using e
  have hlt : r < z⁻¹ := (hs.trans hsP).lt_of_ne (by
    intro eq
    rw [← eq] at he
    linarith [diagonal hr hn])
  refine ⟨z⁻¹,⟨hn,hr,hr1,hlt,?_⟩,hsP⟩
  rw [t,inv_pow,inv_eq_one_div (r^n),eq_div_iff (pow_ne_zero _ hr.ne'),mul_comm]
  exact he

theorem select {p r : ℝ} {n : ℕ} (hn : 0 < n) (hp : p ≤ 1)
    (hb : 0 < p+r) (hr : r < 1) :
    (∃ R, Balanced p R n ∧ r ≤ R) ∨ (∃ P, Balanced P r n ∧ p ≤ P) := by
  by_cases hneg : r ≤ 0
  · have hp0 : 0 < p := by linarith
    obtain ⟨R,hR,hrR⟩ := balance_up hn hp0 hp (le_refl 0) hp0.le
      (by simp [zero_pow hn.ne'])
    exact Or.inl ⟨R,hR,hneg.trans hrR⟩
  have hr0 := lt_of_not_ge hneg
  rcases le_total p r with hle|hle
  · obtain ⟨P,hP,hpP⟩ := balance_right hn hr0 hr le_rfl (diagonal hr0 hn).le
    exact Or.inr ⟨P,hP,hle.trans hpP⟩
  · rcases le_total (r^n*a p r n) 1 with h|h
    · exact Or.inl (balance_up hn (hr0.trans_le hle) hp hr0.le hle h)
    · exact Or.inr (balance_right hn hr0 hr hle h)

theorem rate_nonneg (p r : ℝ) (n : ℕ) : 0 ≤ rate p r n :=
  le_trans (pow_nonneg (abs_nonneg _) _) (le_max_right _ _)

theorem Balanced.rate_right {p r P : ℝ} {n : ℕ} (h : Balanced P r n) :
    (a P r n)⁻¹ ≤ rate p r n := by
  rw [h.eqn,t,inv_pow,inv_inv]
  have he : r^n = |r|^n := by rw [abs_of_pos h.r0]
  exact he.le.trans (le_max_right _ _)

end THG
