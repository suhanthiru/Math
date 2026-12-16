import AuditDomain

/-!
Equivalence at the level of attainable sets. Everything in this file
type-checks before the result under review is available.
-/
noncomputable section
set_option maxHeartbeats 1400000
open scoped RealInnerProductSpace Gradient Topology
open Filter InnerProductSpace
namespace Referee
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {μ L h R : ℝ} {N : ℕ}

section Direction
variable [CompleteSpace E]

private theorem along (hd : Differentiable ℝ f) (x d : E) :
    HasDerivAt (fun t : ℝ => f (x+t • d)) ⟪∇ f x,d⟫ 0 := by
  let z := fun t : ℝ => x+t • d
  have dz : HasDerivAt z d 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x)
  have h₀ : z 0 = x := by simp [z]
  simpa only [Function.comp_def,toDual_apply,h₀] using
    (hd (z 0)).hasGradientAt.hasFDerivAt.comp_hasDerivAt (0:ℝ) dz

theorem from_gradient (hd : Differentiable ℝ f) (hc : ConvexOn ℝ Set.univ f)
    (x : E) : Support Set.univ f x (∇ f x) := by
  refine ⟨Set.mem_univ x,?_⟩
  intro y _
  have aux : ⟪∇ f x,y-x⟫ ≤ f y - f x := by
    apply le_of_tendsto (along hd x (y-x)).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht1
    change 0 < t at ht
    change t < 1 at ht1
    have sec := hc.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr ht1.le) ht.le (show 1-t+t=1 by ring)
    change f ((1-t) • x + t • y) ≤ (1-t)*f x + t*f y at sec
    rw [zero_add,zero_smul,add_zero,smul_eq_mul,inv_mul_le_iff₀ ht,
      show x+t • (y-x) = (1-t) • x + t • y by module]
    linarith only [sec]
  linarith only [aux]

theorem only_gradient (hd : Differentiable ℝ f) {x u : E}
    (hs : Support Set.univ f x u) : u = ∇ f x := by
  let d := u - ∇ f x
  have aux : ⟪u,d⟫ ≤ ⟪∇ f x,d⟫ := by
    apply ge_of_tendsto (along hd x d).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have lo := hs.2 (x+t • d) (Set.mem_univ _)
    rw [show x+t • d-x = t • d by module,real_inner_smul_right] at lo
    rw [zero_add,zero_smul,add_zero,smul_eq_mul,le_inv_mul_iff₀ ht]
    linarith only [lo]
  have z : ‖u - ∇ f x‖^2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left]
    change ⟪u,d⟫ - ⟪∇ f x,d⟫ ≤ 0
    exact sub_nonpos.mpr aux
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u-∇ f x)]))

theorem to_original (hμ : 0 ≤ μ) (hL : 0 < L)
    (hd : Differentiable ℝ f) (hc : StrongConvexOn Set.univ μ f)
    (hl : ∀ x y, ‖∇ f x-∇ f y‖ ≤ L*‖x-y‖) :
    Class Set.univ f μ L := by
  refine ⟨Set.univ_nonempty,?_,strongConvexOn_zero.mp (hc.mono hμ),
    ?_,strongConvexOn_iff_convex.mp hc⟩
  · simp only [Set.mem_univ,true_and]
    exact isClosed_le (hd.continuous.comp continuous_fst) continuous_snd
  · intro x y u v hx hy
    rw [only_gradient hd hx,only_gradient hd hy,one_div,inv_mul_le_iff₀ hL]
    exact hl x y
end Direction

theorem unroll {X G : ℕ → E} {g : E → E} {γ : ℝ}
    (hx : ∀ i < N, X (i+1) = X i - γ • G i)
    (hg : ∀ i ≤ N, G i = g (X i)) :
    ∀ i ≤ N, X i = (fun y => y - γ • g y)^[i] (X 0) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ j ih =>
    intro hij
    have hj : j < N := hij
    rw [hx j hj,hg j hj.le,Function.iterate_succ_apply',ih hj.le]

section Sets
variable [FiniteDimensional ℝ E]

theorem same_values (hμ : 0 ≤ μ) (hL : 0 < L) :
    Values E μ L h R N =
      {v : ℝ | ∃ (f : E → ℝ) (s x : E),
        Differentiable ℝ f ∧ StrongConvexOn Set.univ μ f ∧
        (∀ y z, ‖∇ f y-∇ f z‖ ≤ L*‖y-z‖) ∧
        (∀ y, f s ≤ f y) ∧ ‖x-s‖ ≤ R ∧
        ‖∇ f ((fun y => y - (h/L) • ∇ f y)^[N] x)‖ = v} := by
  ext v
  constructor
  · rintro ⟨D,f,s,X,G,hf,⟨hs,hm,hr⟩,hsup,hstep,hv⟩
    obtain ⟨_,hd,hc,hl,hmin⟩ := hf.standard hL hs hm
    have eq (i) (hi : i ≤ N) : G i = ∇ f (X i) := (hf.actual hL hs hm (hsup i hi)).gradient.symm
    refine ⟨f,s,X 0,hd,hc,hl,hmin,hr,?_⟩
    rw [← unroll hstep eq N le_rfl,← eq N le_rfl]
    exact hv
  · rintro ⟨f,s,x,hd,hc,hl,hmin,hr,hv⟩
    let X := fun i => (fun y => y - (h/L) • ∇ f y)^[i] x
    refine ⟨Set.univ,f,s,X,fun i => ∇ f (X i),to_original hμ hL hd hc hl,
      ⟨Set.mem_univ _,fun y _ => hmin y,hr⟩,?_,?_,hv⟩
    · exact fun i _ => from_gradient hd (strongConvexOn_zero.mp (hc.mono hμ)) _
    · intro i _
      exact Function.iterate_succ_apply' _ _ _

end Sets

theorem answer_forms (μ L h R : ℝ) (N : ℕ) :
    answer μ L h R N =
    (let κ := μ / L
     let P := if κ = 0 then 1/(1+N*h) else
       if 1-κ*h = 0 then 0 else κ/(κ-1+((1-κ*h)⁻¹)^N)
     L*R*max P (|1-h|^N)) := by
  unfold answer
  simp only [zpow_neg,zpow_natCast,inv_pow,add_comm (N*h) 1]

/-- Check that the printed denominator itself does not acquire a spurious
value from Lean's total division when κ>0 and the original base is nonzero. -/
theorem denominator {κ h : ℝ} (N : ℕ) (hk : 0 < κ) (hk1 : κ ≤ 1)
    (hh : 0 ≤ h) (hh' : h ≤ 2) (hp : 1-κ*h ≠ 0) :
    κ - 1 + (1-κ*h)^(-(N:ℤ)) ≠ 0 := by
  let p := 1-κ*h
  have hp' : |p| ≤ 1 := by
    unfold p
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hn : p^N ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hp'
  have hne : p^N ≠ 0 := pow_ne_zero _ hp
  have he : (κ-1+p^(-(N : ℤ))) * p^N = 1 - (1-κ)*p^N := by
    rw [add_mul,zpow_neg,zpow_natCast,inv_mul_cancel₀ hne]
    ring
  intro hz
  change κ-1+p^(-(N:ℤ)) = 0 at hz
  rw [hz,zero_mul] at he
  nlinarith only [hk,he,mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hn)]

end Referee
