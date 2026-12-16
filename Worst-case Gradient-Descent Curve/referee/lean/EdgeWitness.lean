import AuditTarget
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Finite falsification of a relaxation, *not* of THG. Exact real Euclidean
norms, inner products and the unsquared factor of the independent target.
At every step the triple consisting of the minimizer and both endpoints
passes all six directed inequalities strictly. Nonadjacent pairs fail.
-/
noncomputable section
open scoped RealInnerProductSpace
set_option maxHeartbeats 3000000
namespace Referee.Edges

abbrev V := Space 2
def v (a b : ℝ) : V := WithLp.toLp 2 (fun i => if i = 0 then a else b)

structure Sample where
  x : V
  g : V
  f : ℝ

def slack (a b : Sample) : ℝ :=
  2*(a.f-b.f-⟪b.g,a.x-b.x⟫) - ‖a.g-b.g‖^2 -
  (1/8)/(1-1/8)*‖(a.x-b.x)-(a.g-b.g)‖^2

def origin : Sample := ⟨0,0,0⟩

def pair (a b : Sample) : Prop := 0 < slack a b ∧ 0 < slack b a

def step (a b : Sample) : Prop :=
  b.x = a.x - (3/2:ℝ) • a.g ∧ pair a b ∧ pair origin a ∧ pair origin b

def a₀ : Sample := ⟨v 131 0,v 47 39,3663⟩
def a₁ : Sample := ⟨v (121/2) (-117/2),v 8 (-33),1593⟩
def a₂ : Sample := ⟨v (97/2) (-9),v 21 3,699⟩
def a₃ : Sample := ⟨v 17 (-27/2),v 15 (-7),141⟩

private theorem formulas (x y g k X Y G K f F : ℝ) :
    slack ⟨v x y,v g k,f⟩ ⟨v X Y,v G K,F⟩ =
      2*(f-F-(G*(x-X)+K*(y-Y))) - ((g-G)^2+(k-K)^2) -
      (1/7)*(((x-X)-(g-G))^2+((y-Y)-(k-K))^2) := by
  simp [slack,v,PiLp.inner_apply,EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  ring

private theorem ov : origin = ⟨v 0 0,v 0 0,0⟩ := by
  have h : v 0 0 = 0 := by ext i; simp [v]
  simp [origin,h]

private theorem upd (x y g k : ℝ) :
    v x y - (3/2:ℝ) • v g k = v (x-3/2*g) (y-3/2*k) := by
  ext i
  by_cases hi : i = 0 <;> simp [v,hi]

private theorem sq (x y : ℝ) : ‖v x y‖^2 = x^2+y^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,v,Real.norm_eq_abs,sq_abs]

theorem local_failure :
    ‖a₀.x‖ = 131 ∧ step a₀ a₁ ∧ step a₁ a₂ ∧ step a₂ a₃ ∧
    answer (1/8) 1 (3/2) 131 3 < ‖a₃.g‖ ∧
    slack a₀ a₂ < 0 ∧ slack a₂ a₀ < 0 := by
  have nx : ‖a₀.x‖^2 = 131^2 := by norm_num [a₀,sq]
  have ng : ‖a₃.g‖^2 = 274 := by norm_num [a₃,sq]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · nlinarith only [nx,norm_nonneg a₀.x]
  · norm_num [step,pair,ov,a₀,a₁,upd,formulas]
  · norm_num [step,pair,ov,a₁,a₂,upd,formulas]
  · norm_num [step,pair,ov,a₂,a₃,upd,formulas]
  · have exactValue : answer (1/8) 1 (3/2) 131 3 = 131*(2197/17389) := by
      norm_num [answer,zpow_neg,max_def]
    rw [exactValue]
    nlinarith only [ng,norm_nonneg a₃.g]
  · norm_num [a₀,a₂,formulas]
  · norm_num [a₀,a₂,formulas]

#print axioms Referee.Edges.local_failure

end Referee.Edges
