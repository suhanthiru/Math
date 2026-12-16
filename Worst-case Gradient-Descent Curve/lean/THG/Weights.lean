import THG.Scalar

/-! Positive multipliers for the history inequality. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace THG

def scale (p r : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => if j = 0 then 1 else
      scale p r j * (a p r j - t r j) / (a p r j + t r j)

def A (p r : ℝ) (j : ℕ) := (1+t r j)/scale p r j
def C (p r : ℝ) (j : ℕ) := (a p r j-1)/scale p r j
def K (p r : ℝ) := (p+r)/(2*(1+r))
def B (p r : ℝ) (j : ℕ) := K p r*scale p r j*(a p r j-1)
def D (p r : ℝ) (j : ℕ) := K p r*scale p r j*(t r j-1)

@[simp] theorem A_zero (p r : ℝ) : A p r 0 = 0 := by simp [A,scale]
@[simp] theorem C_zero (p r : ℝ) : C p r 0 = 0 := by simp [C,scale]

namespace Balanced
variable {p r : ℝ} {n : ℕ} (h : Balanced p r n)
include h

theorem scale_pos {j : ℕ} (hj : 0 < j) (hn : j ≤ n) : 0 < scale p r j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [scale]
    split
    · norm_num
    · have j0 : 0 < j := by omega
      exact div_pos (mul_pos (ih j0 (by omega)) (sub_pos.mpr (h.prefix_lt j0 (by omega))))
        (by linarith [h.a1 j0,h.t1 j0])

theorem scale_lt {j : ℕ} (hj : 0 < j) (hn : j < n) :
    scale p r (j+1) < scale p r j := by
  have hp := h.scale_pos hj hn.le
  have ht := h.t1 hj
  have ha := h.a1 hj
  rw [scale, if_neg hj.ne', div_lt_iff₀ (by linarith)]
  exact mul_lt_mul_of_pos_left (by linarith) hp

theorem Kpos : 0 < K p r := div_pos h.b0 (mul_pos (by norm_num) h.hr)

theorem Bpos {j : ℕ} (hj : 0 < j) (hn : j ≤ n) : 0 < B p r j :=
  mul_pos (mul_pos h.Kpos (h.scale_pos hj hn)) (sub_pos.mpr (h.a1 hj))
theorem Dpos {j : ℕ} (hj : 0 < j) (hn : j ≤ n) : 0 < D p r j :=
  mul_pos (mul_pos h.Kpos (h.scale_pos hj hn)) (sub_pos.mpr (h.t1 hj))

theorem Ainc {j : ℕ} (hn : j < n) : A p r j < A p r (j+1) := by
  have hp := h.scale_pos (Nat.succ_pos j) hn
  by_cases hj : j = 0
  · subst j
    rw [A_zero]
    exact div_pos (by linarith [h.t1 (by decide : 0 < 1)]) hp
  · have j0 := Nat.pos_of_ne_zero hj
    apply (div_lt_div_iff₀ (h.scale_pos j0 hn.le) hp).mpr
    exact (mul_lt_mul_of_pos_left (h.scale_lt j0 hn) (by linarith [h.t1 j0])).trans
      (mul_lt_mul_of_pos_right (add_lt_add_left (t_strict h.r0 h.r1
        (Nat.lt_succ_self j)) 1) (h.scale_pos j0 hn.le))

theorem Cinc {j : ℕ} (hn : j < n) : C p r j < C p r (j+1) := by
  have hp := h.scale_pos (Nat.succ_pos j) hn
  by_cases hj : j = 0
  · subst j
    rw [C_zero]
    exact div_pos (sub_pos.mpr (h.a1 (by decide : 0 < 1))) hp
  · have j0 := Nat.pos_of_ne_zero hj
    apply (div_lt_div_iff₀ (h.scale_pos j0 hn.le) hp).mpr
    exact (mul_lt_mul_of_pos_left (h.scale_lt j0 hn) (sub_pos.mpr (h.a1 j0))).trans
      (mul_lt_mul_of_pos_right (sub_lt_sub_right (a_strict h.p0 h.hr
        (Nat.lt_succ_self j)) 1) (h.scale_pos j0 hn.le))

private theorem dec {j : ℕ} (hj : 0 < j) (hn : j < n) {u v : ℝ}
    (hineq : v*(a p r j-t r j) < u*(a p r j+t r j)) :
    K p r*scale p r (j+1)*v < K p r*scale p r j*u := by
  have hsum : 0 < a p r j + t r j := by linarith [h.a1 hj,h.t1 hj]
  rw [scale, if_neg hj.ne', mul_assoc, mul_assoc (K p r) (scale p r j) u]
  apply mul_lt_mul_of_pos_left _ h.Kpos
  rw [div_mul_eq_mul_div, div_lt_iff₀ hsum]
  linarith only [mul_lt_mul_of_pos_left hineq (h.scale_pos hj hn.le)]

theorem Bdec {j : ℕ} (hj : 0 < j) (hn : j < n) :
    B p r (j+1) < B p r j := by
  apply h.dec hj hn
  have hd : a p r j - t r j < 2*r*S p j := by
    unfold a
    linarith [h.diff hj]
  have ha : a p r (j+1) - a p r j = (1+r)*w p j := by
    unfold a
    linear_combination (1+r)*S_diff h.p0 j
  have h1 := mul_lt_mul_of_pos_left hd (w_pos h.p0 j)
  have h2 := mul_lt_mul_of_pos_right (h.w_lt j) (mul_pos (mul_pos (by norm_num : (0:ℝ)<2)
    h.r0) (S_pos h.p0 hj))
  have h3 : w p j*(a p r j-t r j) < 2*t r j*S p j := by
    linarith only [h1,h2,congrArg (fun x => 2*x*S p j) (t_succ h.r0 j)]
  have eq : a p r j - 1 = (1+r)*S p j := by unfold a; ring
  have hr := h.hr
  linear_combination (1+r)*h3 + (a p r j-t r j)*ha - 2*t r j*eq

theorem Ddec {j : ℕ} (hj : 0 < j) (hn : j < n) :
    D p r (j+1) < D p r j := by
  apply h.dec hj hn
  have hpos : 0 < t r (j+1)*(1+r)*(t r j-1-(1-r)*S p j) :=
    mul_pos (mul_pos (by linarith [h.t1 (Nat.succ_pos j)]) h.hr) (sub_pos.mpr (h.diff hj))
  have eq :
      (t r j-1)*(a p r j+t r j) - (t r (j+1)-1)*(a p r j-t r j) =
      t r (j+1)*(1+r)*(t r j-1-(1-r)*S p j) := by
    unfold a
    rw [← t_succ h.r0 j]
    ring
  exact sub_pos.mp (eq.symm ▸ hpos)

theorem linkAC {j : ℕ} (hn : j < n) :
    p*C p r (j+1) - r*A p r (j+1) = A p r j+C p r j := by
  have e : p*C p r (j+1) - r*A p r (j+1) =
      (a p r j-t r j)/scale p r (j+1) := by
    unfold C A
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
    congr 1
    linear_combination a_succ h.p0 r j - t_succ h.r0 j
  rw [e]
  by_cases hj : j = 0
  · simp [hj]
  · have j0 := Nat.pos_of_ne_zero hj
    have hsc := h.scale_pos j0 hn.le
    have hd := sub_pos.mpr (h.prefix_lt j0 hn)
    have hs : 0 < a p r j + t r j := by linarith [h.t1 j0,h.a1 j0]
    rw [scale,if_neg hj]
    unfold A C
    field_simp
    ring

theorem linkBD {j : ℕ} (hj : 0 < j) :
    B p r j - D p r j = p*B p r (j+1) + r*D p r (j+1) := by
  have hs : 0 < a p r j + t r j := by linarith [h.t1 hj,h.a1 hj]
  have e : p*(a p r (j+1)-1) + r*(t r (j+1)-1) = a p r j+t r j := by
    linear_combination a_succ h.p0 r j + t_succ h.r0 j
  have v : scale p r (j+1) * (a p r j+t r j) = scale p r j*(a p r j-t r j) := by
    rw [scale,if_neg hj.ne',div_mul_cancel₀ _ hs.ne']
  unfold B D
  linear_combination -K p r * scale p r (j+1)*e - K p r*v

theorem products {j : ℕ} (hj : 0 < j) (hn : j ≤ n) :
    A p r j*B p r j-C p r j*D p r j = (p+r)*S p j ∧
    2*(A p r j*D p r j) = (p+r)*T r j := by
  have hsc := h.scale_pos hj hn
  have hr := h.hr
  unfold A B C D K a T
  constructor <;> field_simp <;> ring

theorem finish : B p r n = D p r n := by
  unfold B D
  rw [h.eqn]

end Balanced
end THG
