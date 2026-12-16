import CompactChoice
import Ledger

/-! A finite inequality on arrays. Values are arbitrary. No smooth
objective is assumed in this module. -/
noncomputable section
set_option maxHeartbeats 1700000
open scoped RealInnerProductSpace
namespace CheckGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p r q t : ℝ} {n : ℕ} {Z : ℕ → Jet E}

def factor (p r : ℝ) (n : ℕ) : ℝ :=
  max (p^n/(p^n+(1+r)*∑ i ∈ Finset.range n, p^i)) (|r|^n)

theorem progress_inverted (hp : 0 < p) (hh : 0 < 1+r) (n : ℕ) :
    (A p r n)⁻¹ ≤ factor p r n := by
  apply le_trans _ (le_max_left _ _)
  rw [← S_poly hp,show p^n+(1+r)*(p^n*S p n) = p^n*A p r n by unfold A; ring]
  have ha : 0 < A p r n := zero_lt_one.trans_le (A_one hp hh.le n)
  have e := pow_pos hp n
  exact le_of_eq (by field_simp)

/-- Across the whole range, a single directed cycle controls the norm.
At r = 1 this control is sharp. No two-way edge test is used. -/
theorem cycle (hb : 0 < p+r) (hp : p ≤ 1) (hr : r ≤ 1) (step : Walk Z n)
    (start : 0 ≤ slack p r origin (Z 0)) (finish : 0 ≤ slack p r (Z n) origin)
    (along : ∀ i < n, 0 ≤ slack p r (Z i) (Z (i+1))) :
    ‖(Z n).g‖ ≤ (1+r)*‖(Z 0).x‖ := by
  have hh : 0 < 1+r := by linarith only [hb,hp]
  have init : slack p r origin (Z 0) + ‖(1+r) • (Z 0).x - (Z 0).g‖^2 =
      (p+r)*((1+r)*‖(Z 0).x‖^2-2*(Z 0).f) := by
    unfold slack U
    simp only [origin]
    jet_expand
    ring
  have term : (1+r)*slack p r (Z n) origin + (1-p)*‖(1+r) • (Z n).x-(Z n).g‖^2 =
      (p+r)*(2*(1+r)*(Z n).f - ‖(Z n).g‖^2) := by
    unfold slack U
    simp only [origin]
    jet_expand
    ring
  have dec (i : ℕ) (hi : i ≤ n) : (Z i).f ≤ (Z 0).f := by
    induction i with
    | zero => exact le_rfl
    | succ k ih =>
      have e : slack p r (Z k) (Z (k+1)) + ‖V r (Z k) (Z (k+1))‖^2 +
          (p+r)*(1-r)*‖(Z k).g‖^2 = (p+r)*(2*((Z k).f-(Z (k+1)).f)) := by
        unfold slack U V
        rw [step k hi]
        jet_expand
        ring
      have zz := add_nonneg (add_nonneg (along k hi)
        (sq_nonneg ‖V r (Z k) (Z (k+1))‖))
        (mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hr)) (sq_nonneg ‖(Z k).g‖))
      rw [e] at zz
      linarith only [nonneg_of_mul_nonneg_right zz hb,ih ((Nat.le_succ k).trans hi)]
  apply le_of_sq_le_sq _ (mul_nonneg hh.le (norm_nonneg _))
  rw [mul_pow]
  have start' := add_nonneg start (sq_nonneg ‖(1+r) • (Z 0).x-(Z 0).g‖)
  have stop' := add_nonneg (mul_nonneg hh.le finish)
      (mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg ‖(1+r) • (Z n).x-(Z n).g‖))
  rw [init] at start'
  rw [term] at stop'
  linarith only [mul_nonneg hh.le (nonneg_of_mul_nonneg_right start' hb),
    nonneg_of_mul_nonneg_right stop' hb,mul_le_mul_of_nonneg_left (dec n le_rfl) hh.le]

theorem finite_bound (hn : 0 < n) (hb : 0 < p+r) (hp : p ≤ 1) (hr : r ≤ 1)
    (step : Walk Z n) (ok : Feasible p r Z n)
    (from0 : ∀ i ≤ n, 0 ≤ slack p r origin (Z i))
    (toN : 0 ≤ slack p r (Z n) origin) :
    ‖(Z n).g‖ ≤ factor p r n * ((1+r)*‖(Z 0).x‖) := by
  have hh : 0 < 1+r := by linarith only [hp,hb]
  have hn0 := mul_nonneg hh.le (norm_nonneg (Z 0).x)
  rcases hr.eq_or_lt with eq|hr
  · subst r
    have aa := cycle hb hp le_rfl step (from0 0 (Nat.zero_le _)) toN
      (fun i hi => ok i hi.le (i+1) hi)
    have one : 1 ≤ factor p 1 n := by
      apply le_trans _ (le_max_right _ _)
      simp
    exact aa.trans (le_mul_of_one_le_left hn0 one)
  have enddata := terminal hb hp hh.le (from0 n le_rfl) toN
  rcases choose_side hn hb hp hr with ⟨u,hu,B⟩|⟨v,hv,B⟩
  · have hhst := first B hb hu step ok
    have bound := close_bound B.ppos hb hh step from0 hhst enddata.1 enddata.2
    have ha : 0 < A p r n := zero_lt_one.trans_le (A_one B.ppos hh.le n)
    exact ((le_inv_mul_iff₀ ha).mpr bound).trans
      (mul_le_mul_of_nonneg_right (progress_inverted B.ppos hh n) hn0)
  · have hhst := last B hb hv step ok
    have hstar (i : ℕ) (hi : i ≤ n) := lower hb hv (from0 i hi)
    have bound := close_bound B.ppos (add_pos B.ppos B.rpos) hh step hstar hhst enddata.1 enddata.2
    rw [B.tie] at bound
    have he : (pay r n)⁻¹ ≤ factor p r n := by
      apply le_trans _ (le_max_right _ _)
      rw [abs_of_pos B.rpos]
      simp [pay]
    exact ((le_inv_mul_iff₀ (pay_pos B.rpos n)).mpr bound).trans
      (mul_le_mul_of_nonneg_right he hn0)

end CheckGD
