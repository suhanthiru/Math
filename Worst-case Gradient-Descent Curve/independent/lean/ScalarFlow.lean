import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-! Two scalar sequences. No interpolation definitions or trajectory lemmas. -/
noncomputable section
set_option maxHeartbeats 1800000
namespace CheckGD

def pay (p : ℝ) (i : ℕ) := (p⁻¹)^i
def S (p : ℝ) (j : ℕ) := ∑ i ∈ Finset.range j, pay p (i+1)
def A (p r : ℝ) (j : ℕ) := 1+(1+r)*S p j
def turn (a t : ℝ) := (a-t)/(a+t)

variable {p r : ℝ} {i n : ℕ}

@[simp] theorem pay_zero (p : ℝ) : pay p 0 = 1 := pow_zero _
@[simp] theorem S_zero (p : ℝ) : S p 0 = 0 := by simp [S]
@[simp] theorem A_zero (p r : ℝ) : A p r 0 = 1 := by simp [A]

theorem pay_pos (hp : 0 < p) (i : ℕ) : 0 < pay p i := pow_pos (inv_pos.mpr hp) i

theorem pay_succ (hp : 0 < p) (i : ℕ) : p * pay p (i+1) = pay p i := by
  unfold pay
  rw [pow_succ',← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

theorem pay_prod (hp : 0 < p) (i : ℕ) : p^i*pay p i = 1 := by
  unfold pay
  rw [← mul_pow,mul_inv_cancel₀ hp.ne',one_pow]

theorem S_succ (p : ℝ) (i : ℕ) : S p (i+1) = S p i + pay p (i+1) := by
  exact Finset.sum_range_succ _ _

theorem S_nonneg (hp : 0 < p) (i : ℕ) : 0 ≤ S p i :=
  Finset.sum_nonneg fun k _ => (pay_pos hp (k+1)).le

theorem S_pos (hp : 0 < p) (hn : 0 < n) : 0 < S p n := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ k => rw [S_succ]; exact add_pos_of_nonneg_of_pos (S_nonneg hp k) (pay_pos hp _)

theorem S_link (hp : 0 < p) (i : ℕ) : p*S p (i+1) = 1+S p i := by
  induction i with
  | zero => rw [S_succ,S_zero,zero_add,pay_succ hp,pay_zero,add_zero]
  | succ j ih =>
    rw [S_succ p (j+1),mul_add,ih,pay_succ hp,S_succ]
    ring

theorem S_geom (hp : 0 < p) (n : ℕ) : pay p n = 1+(1-p)*S p n := by
  have a := S_link hp n
  rw [S_succ,mul_add,pay_succ hp] at a
  linarith only [a]

theorem S_poly (hp : 0 < p) (n : ℕ) :
    p^n * S p n = ∑ i ∈ Finset.range n, p^i := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,mul_assoc,S_link hp,Finset.sum_range_succ,← ih]
    ring

theorem A_link (hp : 0 < p) (r : ℝ) (j : ℕ) :
    p*A p r (j+1) = A p r j + (p+r) := by
  unfold A
  linarith only [congrArg (fun x => (1+r)*x) (S_link hp j)]

theorem A_one (hp : 0 < p) (hr : 0 ≤ 1+r) (j : ℕ) : 1 ≤ A p r j :=
  le_add_of_nonneg_right (mul_nonneg hr (S_nonneg hp j))

theorem pay_inc (hr : 0 < r) (hr1 : r < 1) (i : ℕ) : pay r i < pay r (i+1) := by
  have e := pay_succ hr i
  linarith only [e,mul_lt_mul_of_pos_right hr1 (pay_pos hr (i+1))]

theorem pay_one (hr : 0 < r) (hr1 : r < 1) (j : ℕ) : 1 ≤ pay r j := by
  induction j with
  | zero => exact le_rfl
  | succ i hi => exact hi.trans (pay_inc hr hr1 i).le

theorem E_nonneg (hr : 0 < r) (hr1 : r < 1) (hrp : r < p) (i : ℕ) :
    0 ≤ pay r i - 1 - (1-r)*S p i := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hw : pay p (k+1) ≤ pay r (k+1) := pow_le_pow_left₀
      (inv_nonneg.mpr (hr.trans hrp).le) (by simpa only [one_div] using one_div_le_one_div_of_le hr hrp.le) _
    rw [S_succ]
    linarith only [ih,pay_succ hr k,mul_nonneg (sub_nonneg.mpr hr1.le) (sub_nonneg.mpr hw)]

structure Balanced (p r : ℝ) (n : ℕ) : Prop where
  rpos : 0 < r
  rone : r < 1
  rp : r < p
  tie : A p r n = pay r n

namespace Balanced
variable (B : Balanced p r n)
include B

theorem ppos : 0 < p := B.rpos.trans B.rp

theorem drift (i : ℕ) :
    p*(A p r (i+1)-pay r (i+1)) =
      A p r i-pay r i + (p+r-(p-r)*pay r (i+1)) := by
  linarith only [A_link B.ppos r i,pay_succ B.rpos i]

/-- Once the difference drops below zero, the driving term stays negative. -/
private theorem falling (j : ℕ) (hj : A p r j < pay r j) :
    p+r-(p-r)*pay r (j+1) < 0 := by
  induction j with
  | zero => simp at hj
  | succ i ih =>
    have dec := mul_lt_mul_of_pos_left (pay_inc B.rpos B.rone (i+1)) (sub_pos.mpr B.rp)
    rcases le_or_gt (pay r i) (A p r i) with h|h
    · linarith only [B.drift i,h,dec,mul_neg_of_pos_of_neg B.ppos (sub_neg.mpr hj)]
    · linarith only [ih h,dec]

theorem order (hi : i ≤ n) : pay r i ≤ A p r i := by
  by_contra! dig
  have neg (j : ℕ) (hij : i ≤ j) : A p r j < pay r j := by
    induction j, hij using Nat.le_induction with
    | base => exact dig
    | succ k _ hk =>
      apply lt_of_mul_lt_mul_left _ B.ppos.le
      linarith only [B.drift k,hk,B.falling k hk]
  exact (neg n hi).ne B.tie

theorem turn_pos (hi : i ≤ n) : 0 ≤ turn (A p r i) (pay r i) := by
  have a := B.order hi
  have b := pay_pos B.rpos i
  exact div_nonneg (sub_nonneg.mpr a) (by linarith only [a,b])

theorem turn_one (hi : i ≤ n) : turn (A p r i) (pay r i) ≤ 1 := by
  have a := B.order hi
  have b := pay_pos B.rpos i
  exact (div_le_one (by linarith only [a,b] : 0 < A p r i + pay r i)).mpr
    (by linarith only [b])

theorem turn_link (hi : i ≤ n) :
    turn (A p r i) (pay r i)*(A p r i+pay r i) = A p r i-pay r i := by
  have a := B.order hi
  have b := pay_pos B.rpos i
  exact div_mul_cancel₀ _ (by linarith only [a,b] : A p r i+pay r i ≠ 0)

theorem add_mass (hi : i ≤ n) :
    turn (A p r i) (pay r i)*(1+pay r i) ≤ 1+pay r (i+1) ∧
    turn (A p r i) (pay r i)*(A p r i-1) ≤ A p r (i+1)-1 := by
  have hr := B.rpos
  have h := B.turn_one hi
  have ho := A_one B.ppos (by linarith only [hr] : 0 ≤ 1+r) i
  constructor
  · apply (mul_le_of_le_one_left (by linarith only [pay_pos hr i] : 0 ≤ 1+pay r i) h).trans
    linarith only [pay_inc hr B.rone i]
  · apply (mul_le_of_le_one_left (sub_nonneg.mpr ho) h).trans
    unfold A
    rw [S_succ]
    linarith only [mul_pos (show 0 < 1+r by linarith only [hr]) (pay_pos B.ppos (i+1))]

theorem save_mass (hi : i ≤ n) :
    turn (A p r i) (pay r i)*(A p r (i+1)-1) ≤ A p r i-1 ∧
    turn (A p r i) (pay r i)*(pay r (i+1)-1) ≤ pay r i-1 := by
  have hr := B.rpos
  have hp := B.ppos
  have hw : pay p (i+1) ≤ pay r (i+1) :=
    pow_le_pow_left₀ (inv_nonneg.mpr hp.le)
      (by simpa only [one_div] using one_div_le_one_div_of_le hr B.rp.le) _
  have den : 0 < A p r i + pay r i := by
    linarith only [B.order hi,pay_pos hr i]
  have e := E_nonneg hr B.rone B.rp i
  have k : 0 < 1+r := by linarith only [hr]
  unfold turn
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ den]
    have w := mul_nonneg (pay_pos hp (i+1)).le e
    have g := mul_nonneg (mul_nonneg hr.le (S_nonneg hp i)) (sub_nonneg.mpr hw)
    unfold A
    rw [S_succ]
    have eq := congrArg (fun z => (1+r)*S p i*z) (pay_succ hr i)
    linarith only [eq,mul_nonneg k.le w,mul_nonneg k.le g]
  · rw [div_mul_eq_mul_div,div_le_iff₀ den]
    unfold A
    rw [← pay_succ hr i] at e ⊢
    linarith only [mul_nonneg (mul_pos k (pay_pos hr (i+1))).le e]

end Balanced
end CheckGD
