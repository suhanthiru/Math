import AuditTarget
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
A direct verification of the function class, independent of the submitted code.
No full-domain assumption, no assumption that any subgradient is supplied, no
assumption that a gradient obtained by totalization gives an actual derivative.
-/
noncomputable section
set_option maxHeartbeats 1500000
open scoped RealInnerProductSpace Gradient Topology NNReal
open Filter Asymptotics InnerProductSpace
namespace Referee

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Set E} {f : E → ℝ} {μ L : ℝ} {s : E}

section Finite
variable [FiniteDimensional ℝ E]

/-- Epigraph compactness gives a global minimum of a regularization. The
restricted values of f are not assumed continuous, even on their domain. -/
theorem regularize (hc : IsClosed {z : E × ℝ | z.1 ∈ D ∧ f z.1 ≤ z.2})
    (hs : s ∈ D) (hm : ∀ y ∈ D, f s ≤ f y)
    (x : E) {c : ℝ} (h : 0 < c) :
    ∃ u ∈ D, ∀ y ∈ D, f u + c/2 * ‖u-x‖^2 ≤ f y + c/2 * ‖y-x‖^2 := by
  let r := ‖s-x‖
  let b := f s + c/2 * r^2
  let φ := fun z : E × ℝ => z.2 + c/2 * ‖z.1-x‖^2
  let S := (Metric.closedBall x r ×ˢ Set.Icc (f s) b) ∩
    {z : E × ℝ | z.1 ∈ D ∧ f z.1 ≤ z.2}
  have compact : IsCompact S :=
    ((isCompact_closedBall x r).prod isCompact_Icc).inter_right hc
  have hs' : (s,f s) ∈ S := by
    have h₀ : f s ≤ b := le_add_of_nonneg_right (by positivity)
    exact ⟨⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]),
      ⟨le_rfl,h₀⟩⟩,hs,le_rfl⟩
  obtain ⟨w,hw,hw'⟩ := compact.exists_isMinOn ⟨_,hs'⟩
    (show Continuous φ by unfold φ; fun_prop).continuousOn
  have hwb : φ w ≤ b := hw' hs'
  refine ⟨w.1,hw.2.1,?_⟩
  intro y hy
  have ht : f w.1 + c/2 * ‖w.1-x‖^2 ≤ φ w := add_le_add hw.2.2 le_rfl
  apply ht.trans
  by_cases he : b ≤ f y + c/2 * ‖y-x‖^2
  · exact hwb.trans he
  have upper := le_of_not_ge he
  have low := hm y hy
  have hfy : f y ≤ b := le_trans (le_add_of_nonneg_right (by positivity)) upper
  have dist : ‖y-x‖ ≤ r := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    apply le_of_mul_le_mul_left _ (show 0 < c/2 by positivity)
    unfold b at upper
    linarith only [upper,low]
  have hy' : (y,f y) ∈ S :=
    ⟨⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact dist),⟨low,hfy⟩⟩,hy,le_rfl⟩
  exact hw' hy'

/- The supporting vector follows by testing the global minimum on a short chord. -/
omit [FiniteDimensional ℝ E] in
theorem chord (hc : ConvexOn ℝ D f) {x u : E} {c : ℝ} (h : 0 < c)
    (hu : u ∈ D) (hp : ∀ y ∈ D, f u + c/2 * ‖u-x‖^2 ≤ f y + c/2 * ‖y-x‖^2) :
    Support D f u (c • (x-u)) := by
  refine ⟨hu,?_⟩
  intro y hy
  let w := y-u
  let A := f u + ⟪c • (x-u), w⟫ - f y
  let B := c/2 * ‖w‖^2
  have hB : 0 ≤ B := by unfold B; positivity
  have bound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : A ≤ t*B := by
    have ht' := sub_nonneg.mpr ht1
    have es : 1-t+t=1 := by ring
    have hm := hp _ (hc.1 hu hy ht' ht.le es)
    have hl := hc.2 hu hy ht' ht.le es
    change f ((1-t) • u + t • y) ≤ (1-t)*f u + t*f y at hl
    have e : ‖(1-t) • u + t • y - x‖^2 =
        ‖u-x‖^2 - 2*t*⟪x-u,w⟫ + t^2*‖w‖^2 := by
      rw [show (1-t) • u + t • y - x = (u-x) + t • w by unfold w; module,
        norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
        show ⟪x-u,w⟫ = -⟪u-x,w⟫ by rw [← inner_neg_left,neg_sub]]
      ring
    rw [e] at hm
    unfold A B
    rw [real_inner_smul_left]
    apply le_of_mul_le_mul_left _ ht
    linarith only [hm,hl]
  suffices ha : A ≤ 0 from sub_nonpos.mp ha
  by_contra! pos
  let t := min 1 (A/(B+1))
  have den : 0 < B+1 := by linarith
  have ht : 0 < t := lt_min zero_lt_one (div_pos pos den)
  have tiny := (le_div_iff₀ den).mp (show t ≤ A/(B+1) from min_le_right _ _)
  linarith only [tiny,bound t ht (min_le_left _ _),ht]

/-- A compact proof of the only fixed point fact required. -/
theorem half_fixed (T : E → E) (h : ∀ x y, 2 * ‖T x - T y‖ ≤ ‖x - y‖) :
    ∃ x, T x = x := by
  let B := Metric.closedBall (0:E) (2*‖T 0‖)
  have zero : (0:E) ∈ B := Metric.mem_closedBall_self (by positivity)
  have self : ∀ x ∈ B, T x ∈ B := by
    intro x hx
    unfold B at hx ⊢
    rw [Metric.mem_closedBall,dist_eq_norm,sub_zero] at hx ⊢
    have ht := h x 0
    rw [sub_zero] at ht
    have tri := norm_add_le (T x-T 0) (T 0)
    rw [sub_add_cancel] at tri
    linarith only [ht,tri,hx]
  have hl : LipschitzWith 1 T := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_eq_norm,NNReal.coe_one,one_mul]
    linarith only [h x y,norm_nonneg (T x - T y)]
  have hc : Continuous (fun x => ‖T x-x‖) := (hl.continuous.sub continuous_id).norm
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0:E) (2*‖T 0‖)).exists_isMinOn
    ⟨_,zero⟩ hc.continuousOn
  have hmin : ‖T x-x‖ ≤ ‖T (T x)-T x‖ := hm (self x hx)
  exact ⟨x, sub_eq_zero.mp (norm_eq_zero.mp (by
    linarith only [hmin,h (T x) x,norm_nonneg (T x-x)]))⟩

omit [FiniteDimensional ℝ E] in
theorem Class.bound (hf : Class D f μ L) (hL : 0 < L) {x y u v : E}
    (hu : Support D f x u) (hv : Support D f y v) :
    ‖u-v‖ ≤ L * ‖x-y‖ := by
  have k := hf.2.2.2.1 x y u v hu hv
  rw [one_div,inv_mul_le_iff₀ hL] at k
  exact k

/-- Every point has a supporting vector. The minimizing point s supplied
by the initial condition suffices for the compactness argument. -/
theorem Class.covers (hf : Class D f μ L) (hL : 0 < L)
    (hs : s ∈ D) (hm : ∀ y ∈ D, f s ≤ f y) (a : E) :
    ∃ u, Support D f a u := by
  have hc : 0 < 3*L := by positivity
  choose P hP hmin using fun x => regularize hf.2.1 hs hm x hc
  have sup (x : E) := chord hf.2.2.1 hc (hP x) (hmin x)
  let T : E → E := fun x => a + (x - P x)
  have contract : ∀ x y, 2 * ‖T x-T y‖ ≤ ‖x-y‖ := by
    intro x y
    have lip := hf.bound hL (sup x) (sup y)
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc] at lip
    have key : 3 * ‖(x-P x)-(y-P y)‖ ≤ ‖P x-P y‖ := by
      apply le_of_mul_le_mul_left _ hL
      linarith only [lip]
    have tri := norm_sub_le (x-y) ((x-P x)-(y-P y))
    rw [show x-y-((x-P x)-(y-P y)) = P x-P y by module] at tri
    rw [show T x-T y = (x-P x)-(y-P y) by unfold T; module]
    linarith only [key,tri]
  obtain ⟨x,hx⟩ := half_fixed T contract
  have eq : a = P x := by
    calc
      a = T x - x + P x := by unfold T; module
      _ = P x := by rw [hx,sub_self,zero_add]
  rw [eq]
  exact ⟨_,sup x⟩


/-- The finite Lipschitz constant rules out any missing domain points. -/
theorem Class.full (hf : Class D f μ L) (hL : 0 < L)
    (hs : s ∈ D) (hm : ∀ y ∈ D, f s ≤ f y) : D = Set.univ := by
  exact Set.eq_univ_of_forall fun a => (hf.covers hL hs hm a).choose_spec.1

/-- Subgradient inequalities sandwich the first-order error. -/
theorem Class.actual (hf : Class D f μ L) (hL : 0 < L)
    (hs : s ∈ D) (hm : ∀ y ∈ D, f s ≤ f y)
    {x u : E} (hu : Support D f x u) : HasGradientAt f u x := by
  rw [hasGradientAt_iff_isLittleO,isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε hL)] with y hy
  rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀ hL] at hy
  obtain ⟨v,hv⟩ := hf.covers hL hs hm y
  have lo := hu.2 y hv.1
  have hi := hv.2 x hu.1
  rw [show x-y = -(y-x) by module,inner_neg_right] at hi
  have h := (real_inner_le_norm (v-u) (y-x)).trans
    (mul_le_mul_of_nonneg_right (hf.bound hL hv hu) (norm_nonneg _))
  rw [inner_sub_left] at h
  have pos : 0 ≤ f y - f x - ⟪u,y-x⟫ := by linarith only [lo]
  rw [Real.norm_eq_abs,abs_of_nonneg pos]
  linarith only [hi,h,mul_le_mul_of_nonneg_right hy.le (norm_nonneg (y-x))]

theorem Class.standard (hf : Class D f μ L) (hL : 0 < L)
    (hs : s ∈ D) (hm : ∀ y ∈ D, f s ≤ f y) :
    D = Set.univ ∧ Differentiable ℝ f ∧ StrongConvexOn Set.univ μ f ∧
    (∀ x y, ‖∇ f x-∇ f y‖ ≤ L * ‖x-y‖) ∧ (∀ y, f s ≤ f y) := by
  have hD := hf.full hL hs hm
  choose u hu using hf.covers hL hs hm
  have act (x : E) := hf.actual hL hs hm (hu x)
  refine ⟨hD, fun x => (act x).differentiableAt,
    strongConvexOn_iff_convex.mpr ?_, ?_, ?_⟩
  · rw [← hD]
    exact hf.2.2.2.2
  · intro x y
    rw [(act x).gradient, (act y).gradient]
    exact hf.bound hL (hu x) (hu y)
  · exact fun y => hm y (hu y).1

end Finite
end Referee
