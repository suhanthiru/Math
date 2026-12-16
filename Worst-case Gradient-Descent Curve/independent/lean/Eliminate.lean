import JetAlgebra

/-! A local elimination. The state consists of two nonnegative scalars
and one vector. All three may be scaled down together at every step. -/
noncomputable section
set_option maxHeartbeats 3200000
open scoped RealInnerProductSpace
namespace CheckGD

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p r a t c d : ℝ} {x y z : Jet E}

def increment (p r a t c d : ℝ) (x y : Jet E) : ℝ :=
  4*(p+r)*(c-1)*(x.f-y.f)+2*(c-d^2)*‖y.g‖^2 -
  2*(r*(c-a)+(a-t^2))*‖x.g‖^2

def up (p r d : ℝ) (x y : Jet E) (v : E) : ℝ :=
  (1+d)*slack p r x y + 2*⟪v,U p x y⟫

def down (p r a t c : ℝ) (x y : Jet E) (v : E) : ℝ :=
  (c-1)*slack p r y x + 2*⟪v-(a-t) • x.g,V r x y⟫

def push (r d : ℝ) (x y : Jet E) (v : E) :=
  v + (1+d) • V r x y

/-- The two curvature modes suffice to eliminate the cross terms. -/
theorem eliminate (step : y.x = x.x - x.g) (hc : p*c = a+(p+r)) (hd : r*d = t)
    (v : E) :
    increment p r a t c d x y + 2*(a+t)*⟪v,x.g⟫ =
      2*(c-d)*⟪push r d x y v,y.g⟫ +
      (c-1)*up p r d x y v + (d-1)*down p r a t c x y v := by
  unfold increment up down push slack U V
  rw [show a=p*c-(p+r) by linarith only [hc],← hd]
  rw [show x.x-y.x=x.g by rw [step]; module,show y.x-x.x = -x.g by rw [step]; module]
  jet_expand
  simp only [inner_neg_left,inner_neg_right,real_inner_comm]
  ring

theorem translate (step : y.x = x.x - x.g) (hc : p*c = a+(p+r)) (hd : r*d = t)
    (v : E) :
    push r d x y v - (c+d) • y.g = v-(a-t) • x.g + (c-1) • U p x y := by
  unfold push
  rw [nearV r step,nearU p step,show a=p*c-(p+r) by linarith only [hc],← hd]
  module

theorem consume_up {l m α : ℝ} (v : E) (h : 0 ≤ l+m*slack p r x z+2*⟪v,U p x z⟫)
    (hz : 0 ≤ slack p r x z) (hm : m ≤ 1+d) (ha : 0 ≤ α) (y : Jet E) :
    0 ≤ α*(l+up p r d x y v)+(α*(1+d))*slack p r y z+
      2*⟪α • push r d x y v,U p y z⟫ := by
  have h0 := add_nonneg h (mul_nonneg (sub_nonneg.mpr hm) hz)
  rw [join p r x y z,addU p x y z,inner_add_right] at h0
  unfold up push
  rw [real_inner_smul_left,inner_add_left,real_inner_smul_left]
  linarith only [mul_nonneg ha h0]

theorem consume_down {l m α : ℝ} (v : E)
    (h : 0 ≤ l+m*slack p r z x+2*⟪v-(a-t) • x.g,V r x z⟫)
    (hz : 0 ≤ slack p r z x) (hm : m ≤ c-1) (ha : 0 ≤ α)
    (step : y.x = x.x - x.g) (hc : p*c = a+(p+r)) (hd : r*d = t)
    (link : α*(c+d) = c-d) :
    0 ≤ α*(l+down p r a t c x y v)+(α*(c-1))*slack p r z y+
      2*⟪α • push r d x y v-(c-d) • y.g,V r y z⟫ := by
  have h0 := add_nonneg h (mul_nonneg (sub_nonneg.mpr hm) hz)
  rw [join p r z y x,addV r x y z,inner_add_right,
      show V r z y = -V r y z by unfold V; module,
      show U p y x = -U p x y by unfold U; module,
      inner_neg_left,inner_neg_right,real_inner_comm (U p x y) (V r y z)] at h0
  unfold down
  rw [← link, mul_smul,← smul_sub,translate step hc hd,
      real_inner_smul_left,inner_add_left,real_inner_smul_left]
  linarith only [mul_nonneg ha h0]

end CheckGD
