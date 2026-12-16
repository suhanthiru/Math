import ScalarFlow

/-! Select a balanced inequality by solving on one compact interval.
For the lower-curvature relaxation the interval is in the reciprocal
parameter, including zero, so no argument at infinity is required. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace CheckGD
variable {p r t : ℝ} {n : ℕ}

theorem diagonal (hp : 0 < p) (hn : 0 < n) : 1 < p^n*A p p n := by
  rw [← pay_prod hp n]
  apply mul_lt_mul_of_pos_left _ (pow_pos hp n)
  rw [S_geom hp]
  unfold A
  linarith only [mul_pos hp (S_pos hp hn)]

theorem equality_of_balance (hr : 0 < r) (h : r^n*A p r n = 1) :
    A p r n = pay r n :=
  mul_left_cancel₀ (pow_pos hr n).ne' (h.trans (pay_prod hr n).symm)

private theorem first_root (hn : 0 < n) (hp0 : 0 < p) (hp : p ≤ 1)
    (ht : 0 ≤ t) (htp : t ≤ p) (h : t^n*A p t n ≤ 1) :
    ∃ u, t ≤ u ∧ Balanced p u n := by
  have cont : Continuous (fun x => x^n*A p x n) := by unfold A; fun_prop
  obtain ⟨u,⟨hu,hup⟩,eq⟩ := intermediate_value_Icc htp cont.continuousOn
    (show (1:ℝ) ∈ Set.Icc (t^n*A p t n) (p^n*A p p n) from
      ⟨h,(diagonal hp0 hn).le⟩)
  change u^n*A p u n = 1 at eq
  have hu0 : 0 < u := (ht.trans hu).lt_of_ne (by
    rintro rfl
    rw [zero_pow hn.ne',zero_mul] at eq
    exact zero_ne_one eq)
  have hlt : u < p := hup.lt_of_ne (by rintro rfl; exact (diagonal hp0 hn).ne eq.symm)
  exact ⟨u,hu,hu0,hlt.trans_le hp,hlt,equality_of_balance hu0 eq⟩

def reversed (r : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  r^n*(1+(1+r)* ∑ i ∈ Finset.range n, u^(i+1))

theorem reverse_eq (p r : ℝ) (n : ℕ) :
    reversed r n (p⁻¹) = r^n * A p r n := rfl

private theorem second_root (hn : 0 < n) (hr : 0 < r) (hr1 : r < 1)
    (hp : r ≤ p) (h : 1 ≤ r^n*A p r n) :
    ∃ u, p ≤ u ∧ Balanced u r n := by
  have hp0 := hr.trans_le hp
  have cont : Continuous (reversed r n) := by unfold reversed; fun_prop
  have endpt : reversed r n 0 < 1 := by
    simpa [reversed] using pow_lt_one₀ hr.le hr1 hn.ne'
  obtain ⟨x,⟨hx,hxp⟩,eq⟩ := intermediate_value_Icc (inv_pos.mpr hp0).le cont.continuousOn
    (show (1:ℝ) ∈ Set.Icc (reversed r n 0) (reversed r n p⁻¹) from
      ⟨endpt.le,h⟩)
  have hx0 : 0 < x := hx.lt_of_ne (by rintro rfl; exact endpt.ne eq)
  have hq : p ≤ x⁻¹ := by
    rw [← inv_inv p]
    exact (inv_le_inv₀ (inv_pos.mpr hp0) hx0).mpr hxp
  have e : r^n*A x⁻¹ r n = 1 := by
    rw [← reverse_eq, inv_inv]
    exact eq
  have lt : r < x⁻¹ := (hp.trans hq).lt_of_ne (by
    intro he
    rw [← he] at e
    exact (diagonal hr hn).ne e.symm)
  exact ⟨x⁻¹,hq,hr,hr1,lt,equality_of_balance hr e⟩

/-- The true p need not be positive. No estimate is evaluated at its
reciprocal when p ≤ 0. -/
theorem choose_side (hn : 0 < n) (hb : 0 < p+r) (hp : p ≤ 1) (hr1 : r < 1) :
    (∃ t, r ≤ t ∧ Balanced p t n) ∨ (∃ q, p ≤ q ∧ Balanced q r n) := by
  rcases le_or_gt r 0 with h|hr
  · have hp0 : 0 < p := by linarith only [h,hb]
    obtain ⟨t,ht,B⟩ := first_root hn hp0 hp le_rfl hp0.le
      (by rw [zero_pow hn.ne',zero_mul]; exact zero_le_one)
    exact Or.inl ⟨t,h.trans ht,B⟩
  rcases le_or_gt p r with e|rp
  · obtain ⟨q,hq,B⟩ := second_root hn hr hr1 le_rfl (diagonal hr hn).le
    exact Or.inr ⟨q,e.trans hq,B⟩
  rcases le_total (r^n*A p r n) 1 with k|k
  · exact Or.inl (first_root hn (hr.trans rp) hp hr.le rp.le k)
  · exact Or.inr (second_root hn hr hr1 rp.le k)

end CheckGD
