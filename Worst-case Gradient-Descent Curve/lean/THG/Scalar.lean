import THG.Local

/-! Scalar geometry of a balanced parameter pair. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace THG

def S (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => (1 + S p i)/p

def a (p r : ℝ) (i : ℕ) := 1 + (1+r)*S p i
def t (r : ℝ) (i : ℕ) := r⁻¹ ^ i
def T (r : ℝ) (i : ℕ) := ((t r i)^2-1)/(1+r)
def w (p : ℝ) (i : ℕ) := p⁻¹ ^ (i+1)

structure Balanced (p r : ℝ) (n : ℕ) : Prop where
  nr : 0 < n
  r0 : 0 < r
  r1 : r < 1
  rp : r < p
  eqn : a p r n = t r n

@[simp] theorem S_zero (p : ℝ) : S p 0 = 0 := rfl
@[simp] theorem a_zero (p r : ℝ) : a p r 0 = 1 := by simp [a]
@[simp] theorem t_zero (r : ℝ) : t r 0 = 1 := by simp [t]
@[simp] theorem T_zero (r : ℝ) : T r 0 = 0 := by simp [T]

theorem S_succ {p : ℝ} (hp : 0 < p) (i : ℕ) :
    p*S p (i+1) = 1 + S p i := by
  rw [S, mul_div_cancel₀ _ hp.ne']

theorem a_succ {p : ℝ} (hp : 0 < p) (r : ℝ) (i : ℕ) :
    p*a p r (i+1) = p+r+a p r i := by
  unfold a
  linear_combination (1+r) * S_succ hp i

theorem w_pos {p : ℝ} (hp : 0 < p) (i : ℕ) : 0 < w p i := by
  unfold w
  positivity

theorem S_diff {p : ℝ} (hp : 0 < p) (i : ℕ) :
    S p (i+1) - S p i = w p i := by
  induction i with
  | zero => simp [S,w]
  | succ i ih =>
    have h : p*w p (i+1) = w p i := by
      unfold w
      rw [pow_succ _ (i+1)]
      field_simp
    apply mul_left_cancel₀ hp.ne'
    rw [mul_sub, S_succ hp, S_succ hp, h]
    linarith

theorem S_strict {p : ℝ} (hp : 0 < p) : StrictMono (S p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  exact sub_pos.mp ((S_diff hp i).symm ▸ w_pos hp i)

theorem S_pos {p : ℝ} {i : ℕ} (hp : 0 < p) (hi : 0 < i) : 0 < S p i := by
  simpa using (S_strict hp) hi

theorem S_nonneg {p : ℝ} (hp : 0 < p) (i : ℕ) : 0 ≤ S p i := by
  simpa using (S_strict hp).monotone (Nat.zero_le i)

theorem S_closed {p : ℝ} (hp : 0 < p) (i : ℕ) :
    1+(1-p)*S p i = p⁻¹^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    change 1+(1-p)*((1+S p i)/p) = _
    rw [pow_succ, ← ih]
    field_simp
    ring

theorem t_succ {r : ℝ} (hr : 0 < r) (i : ℕ) : r*t r (i+1) = t r i := by
  unfold t
  rw [pow_succ]
  field_simp

theorem t_strict {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : StrictMono (t r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [← t_succ hr i]
  exact mul_lt_of_lt_one_left (by unfold t; positivity) hr1

theorem T_succ {r : ℝ} (hr : 0 < r) (i : ℕ) :
    r^2*T r (i+1) = T r i + 1 - r := by
  unfold T
  rw [← t_succ hr i]
  field_simp
  ring

theorem a_strict {p r : ℝ} (hp : 0 < p) (hr : 0 < 1+r) :
    StrictMono (a p r) := by
  intro i j hij
  exact add_lt_add_left (mul_lt_mul_of_pos_left (S_strict hp hij) hr) _

namespace Balanced
variable {p r : ℝ} {n : ℕ} (h : Balanced p r n)
include h

theorem p0 : 0 < p := h.r0.trans h.rp
theorem b0 : 0 < p+r := add_pos h.p0 h.r0
theorem hr : 0 < 1+r := by linarith [h.r0]
theorem t1 {i : ℕ} (hi : 0 < i) : 1 < t r i := by
  simpa using (t_strict h.r0 h.r1) hi
theorem a1 {i : ℕ} (hi : 0 < i) : 1 < a p r i := by
  simpa using (a_strict h.p0 h.hr) hi

theorem step_sign (i : ℕ) :
    p*(r^(i+1)*a p r (i+1) - r^i*a p r i) =
      r^i*(r*(p+r)-(p-r)*a p r i) := by
  rw [pow_succ]
  linear_combination r^i*r * a_succ h.p0 r i

/-- The successive increases of r^i a_i change sign at most once. -/
theorem prefix_lt {i : ℕ} (hi : 0 < i) (hin : i < n) : t r i < a p r i := by
  have rp := h.r0
  have pp := h.p0
  have hm := a_strict pp h.hr
  have hn : r^n * a p r n = 1 := by
    rw [h.eqn, t, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ rp.ne')]
  have key : 1 < r^i*a p r i := by
    by_cases hs : (p-r)*a p r i ≤ r*(p+r)
    · have inc : ∀ j, j < i → r^j*a p r j < r^(j+1)*a p r (j+1) := by
        intro j hj
        apply sub_pos.mp
        apply pos_of_mul_pos_right _ pp.le
        rw [h.step_sign]
        exact mul_pos (pow_pos rp _) (sub_pos.mpr
          ((mul_lt_mul_of_pos_left (hm hj) (sub_pos.mpr h.rp)).trans_le hs))
      have many : ∀ j, 0 < j → j ≤ i → 1 < r^j*a p r j := by
        intro j hj
        induction j with
        | zero => omega
        | succ j ih =>
          intro hji
          have step := inc j (by omega)
          by_cases hj0 : j = 0
          · subst j
            simpa using step
          · exact (ih (by omega) (by omega)).trans step
      exact many i hi le_rfl
    · have dec : ∀ j, i ≤ j → r^(j+1)*a p r (j+1) < r^j*a p r j := by
        intro j hj
        apply sub_neg.mp
        apply neg_of_mul_neg_right _ pp.le
        rw [h.step_sign]
        exact mul_neg_of_pos_of_neg (pow_pos rp _) (sub_neg.mpr
          ((lt_of_not_ge hs).trans_le
            (mul_le_mul_of_nonneg_left (hm.monotone hj) (sub_nonneg.mpr h.rp.le))))
      have many : ∀ j, i < j → r^j*a p r j < r^i*a p r i := by
        intro j hj
        induction j with
        | zero => omega
        | succ j ih =>
          have step := dec j (by omega)
          rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with he|hl
          · simpa [he] using step
          · exact step.trans (ih hl)
      simpa [hn] using many n hin
  rw [t, inv_pow, inv_eq_one_div, div_lt_iff₀ (pow_pos rp _), mul_comm]
  exact key

theorem w_lt (i : ℕ) : w p i < t r (i+1) := by
  have invlt : p⁻¹ < r⁻¹ := by simpa only [one_div] using one_div_lt_one_div_of_lt h.r0 h.rp
  exact pow_lt_pow_left₀ invlt (inv_nonneg.mpr h.p0.le) (Nat.succ_ne_zero i)

theorem diff {i : ℕ} (hi : 0 < i) :
    (1-r)*S p i < t r i - 1 := by
  have hc := S_closed h.r0 i
  have s_lt : S p i < S r i := by
    cases i with
    | zero => omega
    | succ j =>
      clear hi hc
      induction j with
      | zero =>
        have he := h.w_lt 0
        simpa [S,w,t] using he
      | succ j ih =>
        have he : w p (j+1) < w r (j+1) := h.w_lt (j+1)
        linarith [S_diff h.p0 (j+1), S_diff h.r0 (j+1)]
  change _ < r⁻¹^i - 1
  linarith [mul_lt_mul_of_pos_left s_lt (sub_pos.mpr h.r1)]

theorem endpoint : S p n - T r n = -S p n*a p r n := by
  have hr := h.hr
  unfold T
  rw [← h.eqn]
  unfold a
  field_simp
  ring

end Balanced
end THG
