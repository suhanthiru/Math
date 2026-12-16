import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
Local interpolation algebra, with the denominator cleared. A jet records
position, scaled gradient, and scaled function value, in that order.
Every lemma in this file is finite algebra.
-/
noncomputable section
set_option maxHeartbeats 2200000
open scoped RealInnerProductSpace
namespace CheckGD

structure Jet (E : Type*) where
  x : E
  g : E
  f : ℝ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p r q t : ℝ} {x y : Jet E}

def origin : Jet E := ⟨0,0,0⟩

def U (p : ℝ) (x y : Jet E) := x.g-y.g - (1-p) • (x.x-y.x)
def V (r : ℝ) (x y : Jet E) := (1+r) • (x.x-y.x) - (x.g-y.g)

def slack (p r : ℝ) (x y : Jet E) : ℝ :=
  (p+r)*(2*(x.f-y.f-⟪y.g,x.x-y.x⟫)-(1-p)*‖x.x-y.x‖^2)-‖U p x y‖^2

def Walk (Z : ℕ → Jet E) (n : ℕ) : Prop :=
  ∀ i < n, (Z (i+1)).x = (Z i).x - (Z i).g

def Feasible (p r : ℝ) (Z : ℕ → Jet E) (n : ℕ) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, 0 ≤ slack p r (Z i) (Z j)

macro "jet_expand" : tactic =>
  `(tactic| simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
     inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
     inner_zero_left,inner_zero_right,real_inner_comm])

theorem join (p r : ℝ) (x y z : Jet E) :
    slack p r x z = slack p r x y + slack p r y z + 2*⟪V r x y,U p y z⟫ := by
  unfold slack U V
  jet_expand
  ring

theorem sector (p r : ℝ) (x y : Jet E) :
    slack p r x y + slack p r y x = 2*⟪V r x y,U p x y⟫ := by
  have e := join p r x y x
  have hz : slack p r x x = 0 := by simp [slack,U]
  rw [hz,show U p y x = -U p x y by unfold U; module,inner_neg_right] at e
  linarith only [e]

theorem addU (p : ℝ) (x y z : Jet E) : U p x z = U p x y + U p y z := by
  unfold U
  module

theorem addV (r : ℝ) (x y z : Jet E) : V r x z = V r x y + V r y z := by
  unfold V
  module

theorem nearU (p : ℝ) (step : y.x = x.x-x.g) :
    U p x y = p • x.g - y.g := by
  unfold U
  rw [step]
  module

theorem nearV (r : ℝ) (step : y.x = x.x-x.g) :
    V r x y = r • x.g + y.g := by
  unfold V
  rw [step]
  module

theorem raise (hb : 0 < p+r) (ht : r ≤ t) (h : 0 ≤ slack p r x y) :
    0 ≤ slack p t x y := by
  have id : (p+r)*slack p t x y = (p+t)*slack p r x y + (t-r)*‖U p x y‖^2 := by
    unfold slack
    ring
  apply nonneg_of_mul_nonneg_right _ hb
  rw [id]
  exact add_nonneg (mul_nonneg (by linarith only [hb,ht]) h)
    (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))

theorem lower (hb : 0 < p+r) (hq : p ≤ q) (h : 0 ≤ slack p r x y) :
    0 ≤ slack q r x y := by
  have id : (p+r)*slack q r x y = (q+r)*slack p r x y + (q-p)*‖V r x y‖^2 := by
    unfold slack U V
    jet_expand
    ring
  apply nonneg_of_mul_nonneg_right _ hb
  rw [id]
  exact add_nonneg (mul_nonneg (by linarith only [hb,hq]) h)
    (mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg _))

theorem decrease (hb : 0 < p+r) (hp : 0 < p) (hr : r ≤ p)
    (step : y.x = x.x-x.g) (a : 0 ≤ slack p r x y) (b : 0 ≤ slack p r y x) :
    ‖y.g‖^2 ≤ p^2*‖x.g‖^2 := by
  have id : (p+r)*(p^2*‖x.g‖^2-‖y.g‖^2) =
      p*(slack p r x y+slack p r y x) + (p-r)*‖U p x y‖^2 := by
    rw [sector, nearU p step, nearV r step]
    jet_expand
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hb
  rw [id]
  exact add_nonneg (mul_nonneg hp.le (add_nonneg a b))
    (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _))

theorem cost (p r : ℝ) (step : y.x = x.x-x.g) :
    (1+r)*(p*‖x.x‖^2-‖y.x‖^2) =
    slack p r origin x + (2*(p+r)*x.f-r*‖x.g‖^2) := by
  rw [step]
  unfold slack U
  simp only [origin]
  jet_expand
  ring

theorem terminal (hb : 0 < p+r) (hp : p ≤ 1) (hh : 0 ≤ 1+r)
    (a : 0 ≤ slack p r origin x) (b : 0 ≤ slack p r x origin) :
    ‖x.g‖^2 ≤ (1+r)^2 * ‖x.x‖^2 ∧ ‖x.g‖^2 ≤ 2*(1+r)*x.f := by
  let d := ‖(1+r) • x.x - x.g‖^2
  have hd : 0 ≤ d := sq_nonneg _
  have e : (p+r)*((1+r)^2 * ‖x.x‖^2-‖x.g‖^2) =
      (1+r)*(slack p r origin x + slack p r x origin) + (p+r+2*(1-p))*d := by
    unfold d slack U
    simp only [origin]
    jet_expand
    ring
  have f : (p+r)*(2*(1+r)*x.f-‖x.g‖^2) =
      (1+r)*slack p r x origin + (1-p)*d := by
    unfold d slack U
    simp only [origin]
    jet_expand
    ring
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hb
    rw [e]
    exact add_nonneg (mul_nonneg hh (add_nonneg a b))
      (mul_nonneg (by linarith only [hp,hb]) hd)
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hb
    rw [f]
    exact add_nonneg (mul_nonneg hh b) (mul_nonneg (sub_nonneg.mpr hp) hd)

end CheckGD
