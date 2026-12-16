import AuditSource
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
Additional checks of boundary conventions and regularity. This file imports
the independent target and mathlib. It does not import the submitted proof.
-/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace Referee.Scope
set_option maxHeartbeats 2300000

/-- The literal right hand side, used only along the regular set. -/
def fraction (μ L h R : ℝ) (n : ℕ) :=
  let k := μ / L
  L*R*max (k/((k-1)+(1-k*h)^(-(n:ℤ)))) (|1-h|^n)

def Regular (μ L h : ℝ) :=
  0 < μ ∧ μ < L ∧ 0 ≤ h ∧ h ≤ 2 ∧ 1-(μ/L)*h ≠ 0

theorem regular {μ L h : ℝ} (a : Regular μ L h) (R : ℝ) (n : ℕ) :
    fraction μ L h R n = polynomial μ L h R n := by
  obtain ⟨hm,hmL,hh,hh2,hp⟩ := a
  have hL := hm.trans hmL
  rw [← Source.rhs_eq n hL hm.le hmL.le hh hh2 R]
  simp [Source.rhs,fraction,(div_pos hm hL).ne',hp]

/-- All four real parameters may vary. The limit point may be singular
in the printed formula or at the equal-curvature boundary. -/
theorem extension_limit {α : Type*} {l : Filter α}
    {u v w z : α → ℝ} {μ L h R : ℝ} (n : ℕ)
    (hL : 0 < L) (hm : 0 ≤ μ) (hmL : μ ≤ L) (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hu : Tendsto u l (𝓝 μ)) (hv : Tendsto v l (𝓝 L))
    (hw : Tendsto w l (𝓝 h)) (hz : Tendsto z l (𝓝 R))
    (he : ∀ᶠ i in l, Regular (u i) (v i) (w i)) :
    Tendsto (fun i => fraction (u i) (v i) (w i) (z i) n) l (𝓝 (Source.rhs μ L h R n)) := by
  let p := 1-(μ/L)*h
  let P (i : α) := 1-u i/v i*w i
  have hp : Tendsto P l (𝓝 p) :=
    tendsto_const_nhds.sub ((hu.div hv hL.ne').mul hw)
  have hs : Tendsto (fun i => ∑ j ∈ Finset.range n, P i^j) l
      (𝓝 (∑ j ∈ Finset.range n, p^j)) :=
    tendsto_finset_sum (f := fun j i => P i ^ j) (a := fun j => p ^ j) (Finset.range n) (fun k _ => hp.pow k)
  have hd : p^n + h * ∑ j ∈ Finset.range n, p^j ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (regular_denominator n (div_nonneg hm hL.le)
      ((div_le_one hL).mpr hmL) hh hh2)).ne'
  have tp := (hp.pow n).div ((hp.pow n).add (hw.mul hs)) hd
  have tq := ((show Tendsto (fun _ : α => (1:ℝ)) l (𝓝 1) from tendsto_const_nhds).sub hw).abs.pow n
  have e : Tendsto (fun i => polynomial (u i) (v i) (w i) (z i) n) l
      (𝓝 (polynomial μ L h R n)) := (hv.mul hz).mul (tp.max tq)
  rw [Source.rhs_eq n hL hm hmL hh hh2 R]
  refine e.congr' ?_
  filter_upwards [he] with i hi
  exact (regular hi (z i) n).symm

def inward (μ L t : ℝ) := (1-t)*μ+t*(L/4)

/-- The regular set actually approaches both singular faces. No limiting
claim about a possibly empty filter of admissible points is needed. -/
theorem singular_approach {μ L h : ℝ} (R : ℝ) (n : ℕ)
    (hL : 0 < L) (hm : 0 ≤ μ) (hmL : μ ≤ L) (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (ha : μ = 0 ∨ 1-(μ/L)*h = 0) :
    (∀ᶠ t in 𝓝[>] (0:ℝ), Regular (inward μ L t) L h) ∧
    Tendsto (fun t => fraction (inward μ L t) L h R n) (𝓝[>] (0:ℝ))
      (𝓝 (Source.rhs μ L h R n)) := by
  have hx : Tendsto (inward μ L) (𝓝[>] (0:ℝ)) (𝓝 μ) := by
    have hc : Continuous (inward μ L) := by unfold inward; fun_prop
    simpa only [inward,sub_zero,one_mul,zero_mul,add_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have good : ∀ᶠ t in 𝓝[>] (0:ℝ), Regular (inward μ L t) L h := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (show (0:ℝ) < 1 by norm_num))] with t ht ht'
    change 0 < t at ht
    change t < 1 at ht'
    have lp : 0 < 1-t := sub_pos.mpr ht'
    refine ⟨?_,?_,hh,hh2,?_⟩
    · unfold inward
      exact add_pos_of_nonneg_of_pos (mul_nonneg lp.le hm) (by positivity)
    · unfold inward
      nlinarith only [mul_le_mul_of_nonneg_left hmL lp.le,mul_pos ht hL]
    · apply ne_of_gt
      have h1 : 0 < 1-h/4 := by linarith
      have h0 : 0 ≤ 1-μ/L*h := by
        rcases ha with e|e
        · simp [e]
        · exact e.ge
      rw [show 1 - inward μ L t / L * h =
          (1-t)*(1-μ/L*h) + t*(1-h/4) by unfold inward; field_simp; ring]
      exact add_pos_of_nonneg_of_pos (mul_nonneg lp.le h0) (mul_pos ht h1)
  exact ⟨good,extension_limit n hL hm hmL hh hh2 hx tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds good⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E → E} {d y : E}

/-- If a firmly nonexpansive mapping is zero at both endpoints,
it vanishes on the segment. -/
theorem segment (firm : ∀ a b, ‖T a-T b‖^2 ≤ ⟪T a-T b,a-b⟫)
    (hz : T 0 = 0) (hd : T d = 0) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    T (t • d) = 0 := by
  have a := firm (t • d) 0
  have b := firm (t • d) d
  rw [hz,sub_zero,sub_zero,real_inner_smul_right] at a
  rw [hd,sub_zero,inner_sub_right,real_inner_smul_right] at b
  have h := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2)
  have i := mul_le_mul_of_nonneg_left b ht.1
  apply norm_eq_zero.mp
  nlinarith only [h,i,norm_nonneg (T (t • d))]

/-- A saturated pair with the previous point can obstruct even two-sided
differentiability of t ↦ T(td) at one. No Hessian symmetry is needed. -/
theorem radial (firm : ∀ a b, ‖T a-T b‖^2 ≤ ⟪T a-T b,a-b⟫)
    (hz : T 0 = 0) (hd : T d = 0)
    (touch : ‖T y‖^2 = ⟪T y,y-d⟫) (pos : 0 < ⟪T y,d⟫) :
    ¬ DifferentiableAt ℝ (fun t : ℝ => T (t • d)) 1 := by
  let V := fun t : ℝ => T (t • d)
  have hV : V 1 = 0 := by simp [V,hd]
  intro diff
  change DifferentiableAt ℝ V 1 at diff
  have flat : HasDerivWithinAt V 0 (Set.Icc 0 1) 1 :=
    (hasDerivWithinAt_const (1:ℝ) (Set.Icc 0 1) (0:E)).congr
      (fun t ht => segment firm hz hd ht) hV
  have un := uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num) 1 (by simp)
  have u : deriv V 1 = 0 := by
    rw [← diff.hasDerivAt.hasDerivWithinAt.derivWithin un,flat.derivWithin un]
  have dv : HasDerivAt V 0 1 := by
    simpa only [u] using diff.hasDerivAt
  let W := fun t : ℝ => T y - V t
  let Z := fun t : ℝ => y - t • d - W t
  have at1 : W 1 = T y := by simp [W,hV]
  have cap : IsLocalMin (fun t => ⟪W t,Z t⟫) 1 := by
    have zero : ⟪W 1,Z 1⟫ = 0 := by
      unfold Z
      rw [at1,one_smul,inner_sub_right,real_inner_self_eq_norm_sq,touch,sub_self]
    filter_upwards with t
    change ⟪W 1,Z 1⟫ ≤ _
    rw [zero]
    unfold Z
    rw [inner_sub_right,real_inner_self_eq_norm_sq]
    exact sub_nonneg.mpr (firm y (t • d))
  have dw : HasDerivAt W 0 1 := by
    simpa only [W,neg_zero] using dv.const_sub (T y)
  have dz : HasDerivAt Z (-d) 1 := by
    simpa only [Z,one_smul,sub_zero] using
      ((((hasDerivAt_id' (1:ℝ)).smul_const d).const_sub y).sub dw)
  have m := cap.hasDerivAt_eq_zero (HasDerivAt.inner ℝ dw dz)
  rw [at1,inner_neg_right,inner_zero_left,add_zero] at m
  linarith

/-- Mixed progress and oscillation give exactly such a contact. The pair
inequality here is the sum of the two interpolation inequalities, after
multiplication by (1-κ)/2 and normalization to L=1. -/
theorem mixed {e : E → E} {κ a b : ℝ} {u v : E} (hk : κ < 1)
    (pair : ∀ x y, 0 ≤ ⟪(e x - e y) - κ • (x-y), (x-y)-(e x-e y)⟫)
    (h0 : e 0 = 0) (h1 : e (u+v) = u+v)
    (h2 : e ((1+a) • u + b • v) = (1+κ*a) • u + b • v)
    (hu : u ≠ 0) (ho : ⟪u,v⟫ = 0) (ha : 0 < a) :
    ¬ DifferentiableAt ℝ (fun t : ℝ => e (t • (u+v))) 1 := by
  let T (x : E) := (1-κ)⁻¹ • (x-e x)
  have hk' := sub_pos.mpr hk
  have firm : ∀ x y, ‖T x-T y‖^2 ≤ ⟪T x-T y,x-y⟫ := by
    intro x y
    let z := (x-y)-(e x-e y)
    have hd : T x-T y = (1-κ)⁻¹ • z := by unfold T z; module
    have h := pair x y
    have hv : (e x-e y)-κ • (x-y) = (1-κ) • (x-y)-z := by unfold z; module
    change 0 ≤ ⟪(e x-e y)-κ • (x-y),z⟫ at h
    rw [hv,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm z (x-y)] at h
    rw [hd,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk'),real_inner_smul_left]
    field_simp
    linarith only [h]
  let y := (1+a) • u + b • v
  have hy : T y = a • u := by
    unfold T y
    rw [h2,show (1+a) • u + b • v - ((1+κ*a) • u + b • v) =
      (1-κ) • (a • u) by module, inv_smul_smul₀ hk'.ne']
  have touch : ‖T y‖^2 = ⟪T y,y-(u+v)⟫ := by
    rw [hy,show y-(u+v) = a • u+(b-1) • v by unfold y; module,
      inner_add_right,real_inner_self_eq_norm_sq,real_inner_smul_left,
      real_inner_smul_right,ho,mul_zero,mul_zero,add_zero]
  have pos : 0 < ⟪T y,u+v⟫ := by
    rw [hy,real_inner_smul_left,inner_add_right,ho,add_zero,real_inner_self_eq_norm_sq]
    exact mul_pos ha (pow_pos (norm_pos_iff.mpr hu) 2)
  intro h
  apply radial firm (by simp [T,h0]) (by simp [T,h1]) touch pos
  exact (((hasDerivAt_id' 1).smul_const (u+v)).differentiableAt.sub h).const_smul (1-κ)⁻¹

#print axioms Referee.Scope.regular
#print axioms Referee.Scope.extension_limit
#print axioms Referee.Scope.singular_approach
#print axioms Referee.Scope.segment
#print axioms Referee.Scope.radial
#print axioms Referee.Scope.mixed

end Referee.Scope
