import AuditSource

/-!
A direct, radial sharpness test independent of the submitted proof.
The minimizer s and the initial point x are both prescribed. The same
objective family works on rays of any direction and in dimension zero.
The construction uses the Euclidean ball projection and proves its own
support, curvature and Lipschitz properties.
-/
noncomputable section
set_option maxHeartbeats 1500000
open scoped RealInnerProductSpace Gradient Topology
open Filter Asymptotics InnerProductSpace
namespace Referee.Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ L h t : ℝ} {x y s : E}

/-- Projection onto the closed ball of radius t at zero, for t ≥ 0. -/
def clip (t : ℝ) (x : E) : E :=
  if ‖x‖ ≤ t then x else (t/‖x‖) • x

theorem inside (ht : 0 ≤ t) (x : E) : ‖clip t x‖ ≤ t := by
  unfold clip
  split
  · assumption
  · next hx =>
    have k : 0 < ‖x‖ := ht.trans_lt (lt_of_not_ge hx)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ht k.le),div_mul_cancel₀ _ k.ne']

theorem projection (ht : 0 ≤ t) (hy : ‖y‖ ≤ t) (x : E) :
    ⟪x-clip t x,y-clip t x⟫ ≤ 0 := by
  unfold clip
  split
  · simp
  · next hxt =>
    have hx := lt_of_not_ge hxt
    have hp := ht.trans_lt hx
    have ha : 0 ≤ 1-t/‖x‖ := sub_nonneg.mpr ((div_le_one hp).mpr hx.le)
    rw [show x - (t/‖x‖) • x = (1-t/‖x‖) • x by module,real_inner_smul_left]
    apply mul_nonpos_of_nonneg_of_nonpos ha
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,sub_nonpos]
    have a := (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy hp.le)
    rw [pow_two,← mul_assoc,div_mul_cancel₀ _ hp.ne',mul_comm t]
    exact a

theorem nonexpansive (ht : 0 ≤ t) (x y : E) :
    ‖clip t x-clip t y‖ ≤ ‖x-y‖ := by
  have a := projection ht (inside ht y) x
  have b := projection ht (inside ht x) y
  rw [show clip t y-clip t x = -(clip t x-clip t y) by module,inner_neg_right] at a
  let u := clip t x-clip t y
  have c : ‖u‖^2 ≤ ⟪x-y,u⟫ := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left]
    unfold u
    rw [inner_sub_left]
    rw [inner_sub_left] at a b
    linarith only [a,b]
  rcases (norm_nonneg u).eq_or_lt with he|hp
  · change ‖u‖ ≤ _
    exact he.ge.trans (norm_nonneg _)
  · have q := c.trans (real_inner_le_norm (x-y) u)
    rw [pow_two] at q
    exact le_of_mul_le_mul_right q hp

def huber (t : ℝ) (x : E) : ℝ := ⟪clip t x,x⟫ - ‖clip t x‖^2/2

theorem support (ht : 0 ≤ t) (x y : E) :
    huber t x + ⟪clip t x,y-x⟫ ≤ huber t y := by
  have c := projection ht (inside ht x) y
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,
    real_inner_comm (clip t x) y,real_inner_comm (clip t y) y,
    real_inner_comm (clip t x) (clip t y)] at c
  have a := sq_nonneg ‖clip t x-clip t y‖
  rw [norm_sub_sq_real] at a
  unfold huber
  rw [inner_sub_right]
  linarith only [a,c]

def objective (μ L t : ℝ) (s x : E) : ℝ :=
  μ/2 * ‖x-s‖^2 + (L-μ) * huber t (x-s)

def field (μ L t : ℝ) (s x : E) : E :=
  μ • (x-s) + (L-μ) • clip t (x-s)

theorem model (ht : 0 ≤ t) (hm : μ ≤ L) (s x y : E) :
    objective μ L t s x + ⟪field μ L t s x,y-x⟫ + μ/2*‖y-x‖^2 ≤
    objective μ L t s y := by
  have a := mul_le_mul_of_nonneg_left (support ht (x-s) (y-s)) (sub_nonneg.mpr hm)
  rw [show y-s-(x-s) = y-x by module] at a
  unfold objective field
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have b := congrArg (fun v : ℝ => μ*v) (norm_add_sq_real (x-s) (y-x))
  rw [show x-s+(y-x) = y-s by module] at b
  linarith only [a,b]

theorem lip (ht : 0 ≤ t) (hm : μ ≤ L) (hμ : 0 ≤ μ) (s x y : E) :
    ‖field μ L t s x - field μ L t s y‖ ≤ L * ‖x-y‖ := by
  rw [show field μ L t s x - field μ L t s y =
    μ • (x-y) + (L-μ) • (clip t (x-s) - clip t (y-s)) by unfold field; module]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hμ,
      abs_of_nonneg (sub_nonneg.mpr hm)]
  have l := nonexpansive ht (x-s) (y-s)
  rw [show x-s-(y-s) = x-y by module] at l
  linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hm)]

theorem tangent (ht : 0 ≤ t) (hm : μ ≤ L) (hμ : 0 ≤ μ) (s x y : E) :
    objective μ L t s x + ⟪field μ L t s x,y-x⟫ ≤ objective μ L t s y := by
  exact (le_add_of_nonneg_right (mul_nonneg (div_nonneg hμ (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg ‖y-x‖))).trans (model ht hm s x y)

theorem minimum (ht : 0 ≤ t) (hm : μ ≤ L) (hμ : 0 ≤ μ) (s y : E) :
    objective μ L t s s ≤ objective μ L t s y := by
  have hz : field μ L t s s = 0 := by simp [field,clip,ht]
  simpa only [hz,inner_zero_left,add_zero] using tangent ht hm hμ s s y

theorem strong (ht : 0 ≤ t) (hm : μ ≤ L) (s : E) :
    StrongConvexOn Set.univ μ (objective μ L t s) := by
  let F := fun x => objective μ L t s x - μ/2 * ‖x‖^2
  let G := fun x => field μ L t s x - μ • x
  have tan (x y : E) : F x + ⟪G x,y-x⟫ ≤ F y := by
    unfold F G
    rw [inner_sub_left,real_inner_smul_left]
    have e := congrArg (fun v : ℝ => μ*v) (norm_add_sq_real x (y-x))
    rw [show x+(y-x) = y by module] at e
    linarith only [e,model ht hm s x y]
  apply strongConvexOn_iff_convex.mpr
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let z := a • x+b • y
  change F z ≤ a*F x + b*F y
  have base : a • (x-z) + b • (y-z) = 0 := by
    rw [smul_sub,smul_sub,show a • x-a • z+(b • y-b • z) =
      a • x+b • y - (a • z+b • z) by module,← add_smul,hab,one_smul]
    exact sub_self z
  have dot : a*⟪G z,x-z⟫ + b*⟪G z,y-z⟫ = 0 := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,base,
      inner_zero_right]
  linarith only [dot,mul_le_mul_of_nonneg_left (tan z x) ha,
    mul_le_mul_of_nonneg_left (tan z y) hb,congrArg (fun a => a * F z) hab]

variable [CompleteSpace E]

theorem actual (ht : 0 ≤ t) (hm : μ ≤ L) (hμ : 0 ≤ μ) (hL : 0 < L) (s x : E) :
    HasGradientAt (objective μ L t s) (field μ L t s x) x := by
  rw [hasGradientAt_iff_isLittleO,isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε hL)] with y hy
  rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀ hL] at hy
  have lo := tangent ht hm hμ s x y
  have hi := tangent ht hm hμ s y x
  rw [show x-y = -(y-x) by module,inner_neg_right] at hi
  have h := (real_inner_le_norm (field μ L t s y-field μ L t s x) (y-x)).trans
    (mul_le_mul_of_nonneg_right (lip ht hm hμ s y x) (norm_nonneg _))
  rw [inner_sub_left] at h
  have pos : 0 ≤ objective μ L t s y - objective μ L t s x -
      ⟪field μ L t s x,y-x⟫ := by linarith only [lo]
  rw [Real.norm_eq_abs,abs_of_nonneg pos]
  linarith only [hi,h,mul_le_mul_of_nonneg_right hy.le (norm_nonneg (y-x))]

theorem admissible (ht : 0 ≤ t) (hm : μ ≤ L) (hμ : 0 ≤ μ) (hL : 0 < L) (s : E) :
    Source.Smooth (fun y => ↑(objective μ L t s y)) μ L ∧
    Differentiable ℝ (objective μ L t s) ∧
    (∀ y, objective μ L t s s ≤ objective μ L t s y) ∧
    ∀ y, ∇ (objective μ L t s) y = field μ L t s y := by
  have grad := actual ht hm hμ hL s
  have hd : Differentiable ℝ (objective μ L t s) := fun x => (grad x).differentiableAt
  refine ⟨Source.lift_iff.mpr (to_original hμ hL hd (strong ht hm s) ?_),
    hd,minimum ht hm hμ s,fun x => (grad x).gradient⟩
  intro x y
  rw [(grad x).gradient,(grad y).gradient]
  exact lip ht hm hμ s x y

end Referee.Radial
