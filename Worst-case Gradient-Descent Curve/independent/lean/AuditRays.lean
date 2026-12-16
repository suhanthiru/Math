import AuditRadial

/-!
Direct lower bounds on each branch, with a prescribed minimizer and
prescribed initial point. No imports from the submission. The only place
where an upper bound is used is the final conditional maximum theorem.
-/
noncomputable section
set_option maxHeartbeats 1500000
open scoped RealInnerProductSpace Gradient
namespace Referee.Radial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ L h t p : ℝ} {N : ℕ}

theorem clip_ray {a c : ℝ} (hc : 0 ≤ c) (ha : c ≤ a) (x : E) :
    clip (c*‖x‖) (a • x) = c • x := by
  by_cases hx : x = 0
  · simp [hx,clip]
  have hn := norm_pos_iff.mpr hx
  have ha0 := hc.trans ha
  unfold clip
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha0]
  split
  · next k =>
    rw [le_antisymm (le_of_mul_le_mul_right k hn) ha]
  · next k =>
    have hp : 0 < a := hc.trans_lt (lt_of_mul_lt_mul_right (lt_of_not_ge k) hn.le)
    rw [smul_smul,show c*‖x‖/(a*‖x‖)*a = c by field_simp]

def sum (p : ℝ) (j : ℕ) := ∑ i ∈ Finset.range j, p^i

def den (p h : ℝ) (N : ℕ) := p^N + h*sum p N

theorem telescope (p : ℝ) (j : ℕ) : (1-p)*sum p j = 1-p^j := by
  induction j with
  | zero => simp [sum]
  | succ n ih =>
    unfold sum at *
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem weights (hp : 0 ≤ p) (hh : 0 ≤ h) {i N : ℕ} (hi : i ≤ N) :
    p^N ≤ den p h N-h*sum p i := by
  have hs : sum p i ≤ sum p N := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi)
      (fun j _ _ => pow_nonneg hp j)
  unfold den
  linarith only [mul_le_mul_of_nonneg_left hs hh]

theorem linear (hm : μ*h = L*(1-p)) (i N : ℕ) :
    μ*(den p h N-h*sum p i)+(L-μ)*p^N = L*p^i := by
  unfold den
  linarith only [congrArg (fun a => a*(sum p N - sum p i)) hm,
    congrArg (fun a => L*a) (telescope p N),congrArg (fun a => L*a) (telescope p i)]

variable [CompleteSpace E]

def Run (s x : E) (μ L h t : ℝ) (N : ℕ) (value : ℝ) : Prop :=
  ∃ X : ℕ → E, X 0 = x ∧
     (∀ i < N, X (i+1) = X i - (h/L) • ∇ (objective μ L t s) (X i)) ∧
     ‖∇ (objective μ L t s) (X N)‖ = value

private theorem realize (s x : E) (a g : ℕ → ℝ)
    (ht : 0 ≤ t) (hm : μ ≤ L) (hμ : 0 ≤ μ) (hL : 0 < L)
    (init : a 0 = 1) (next_step : ∀ i < N, a (i+1) = a i - h*g i)
    (grad : ∀ i ≤ N, field μ L t s (s + a i • (x-s)) = (L*g i) • (x-s)) :
    Run s x μ L h t N (L * ‖x-s‖ * |g N|) := by
  have hg := (admissible ht hm hμ hL s).2.2.2
  refine ⟨fun i => s+a i • (x-s),?_,?_,?_⟩
  · dsimp only
    rw [init,one_smul]
    module
  · intro i hi
    dsimp only
    rw [hg,grad i hi.le,next_step i hi,smul_smul,
      show h/L*(L*g i)=h*g i by field_simp]
    module
  · rw [hg,grad N le_rfl,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hL]
    ring

theorem quadratic (s x : E) (hm : μ ≤ L) (hμ : 0 ≤ μ) (hL : 0 < L)
    (hh : 0 ≤ h) (hh2 : h ≤ 2) (N : ℕ) :
    Run s x μ L h ‖x-s‖ N (L * ‖x-s‖ * |1-h|^N) := by
  have ha : |1-h| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [← abs_pow]
  refine realize s x (fun i => (1-h)^i) (fun i => (1-h)^i) (norm_nonneg _)
    hm hμ hL (pow_zero _) ?_ ?_
  · intro i _
    dsimp only
    rw [pow_succ]
    ring
  · intro i _
    have a : ‖(1-h)^i • (x-s)‖ ≤ ‖x-s‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)
    unfold field
    rw [add_sub_cancel_left,show clip ‖x-s‖ ((1-h)^i • (x-s)) = (1-h)^i • (x-s)
      from if_pos a]
    module

theorem progress (s x : E) (hm : μ ≤ L) (hμ : 0 ≤ μ) (hL : 0 < L)
    (hh : 0 ≤ h) (hp : 0 < p) (hpdef : μ*h = L*(1-p)) (N : ℕ) :
    let c := p^N / den p h N
    c*‖x-s‖ ∈ Set.Icc (0:ℝ) ‖x-s‖ ∧
    Run s x μ L h (c*‖x-s‖) N (L * ‖x-s‖ * c) := by
  dsimp only
  have w0 := weights hp.le hh (Nat.zero_le N)
  simp only [sum,Finset.range_zero,Finset.sum_empty,mul_zero,sub_zero] at w0
  have hD : 0 < den p h N := (pow_pos hp N).trans_le w0
  have hc := div_nonneg (pow_nonneg hp.le N) hD.le
  have hT := mul_nonneg hc (norm_nonneg (x-s))
  refine ⟨⟨hT,mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hD).mpr w0)⟩,?_⟩
  let a := fun i => (den p h N-h*sum p i)/den p h N
  let g := fun i : ℕ => p^i/den p h N
  have hg : g N = |g N| := (abs_of_nonneg hc).symm
  change Run s x μ L h _ N (L*‖x-s‖*g N)
  rw [hg]
  refine realize s x a g hT hm hμ hL ?_ ?_ ?_
  · simp [a,sum,div_self hD.ne']
  · intro i _
    unfold a g
    rw [show sum p (i+1) = sum p i+p^i by unfold sum; rw [Finset.sum_range_succ]]
    ring
  · intro i hi
    have ha : p^N/den p h N ≤ a i := div_le_div_of_nonneg_right
      (weights hp.le hh hi) hD.le
    unfold field
    rw [add_sub_cancel_left,clip_ray hc ha,smul_smul,smul_smul,← add_smul]
    congr 1
    unfold a g
    rw [← mul_div_assoc,← mul_div_assoc,← add_div,linear hpdef,mul_div_assoc]

private theorem dominates {N : ℕ} (hμ : 0 ≤ μ) (hm : μ ≤ L) (hL : 0 < L)
    (hh : 0 ≤ h) (hh2 : h ≤ 2) (hp : 1-μ/L*h ≤ 0) :
    (1-μ/L*h)^N / den (1-μ/L*h) h N ≤ |1-h|^N := by
  have hd : 1 ≤ den (1-μ/L*h) h N :=
    regular_denominator N (div_nonneg hμ hL.le) ((div_le_one hL).mpr hm) hh hh2
  have a : |1-μ/L*h| ≤ |1-h| := by
    rw [abs_of_nonpos hp]
    exact (show -(1-μ/L*h) ≤ -(1-h) by
      linarith only [mul_le_mul_of_nonneg_right ((div_le_one hL).mpr hm) hh]).trans
      (neg_le_abs (1-h))
  apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)).mpr
  apply (le_abs_self _).trans
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) a N).trans
    (le_mul_of_one_le_right (pow_nonneg (abs_nonneg _) N) hd)

/-- A single family realizes the optimum for any prescribed s and x.
No dimension restriction or nonzero displacement is necessary. -/
theorem exhibits (s x : E) (hm : μ ≤ L) (hμ : 0 ≤ μ) (hL : 0 < L)
    (hh : 0 ≤ h) (hh2 : h ≤ 2) (N : ℕ) :
    ∃ t ∈ Set.Icc (0:ℝ) ‖x-s‖,
      Source.Smooth (fun y => ↑(objective μ L t s y)) μ L ∧
      Differentiable ℝ (objective μ L t s) ∧
      (∀ y, objective μ L t s s ≤ objective μ L t s y) ∧
      Run s x μ L h t N (Source.rhs μ L h ‖x-s‖ N) := by
  rw [Source.rhs_eq N hL hμ hm hh hh2]
  let p := 1-μ/L*h
  rw [show polynomial μ L h ‖x-s‖ N = L * ‖x-s‖ * max (p^N / den p h N) (|1-h|^N) by rfl]
  rcases le_or_gt (p^N / den p h N) (|1-h|^N) with k|k
  · rw [max_eq_right k]
    obtain ⟨A,B,C,_⟩ := admissible (norm_nonneg (x-s)) hm hμ hL s
    exact ⟨‖x-s‖,⟨norm_nonneg _,le_rfl⟩,A,B,C,quadratic s x hm hμ hL hh hh2 N⟩
  · have hp : 0 < p := lt_of_not_ge fun hu => k.not_ge
      (dominates hμ hm hL hh hh2 hu)
    rw [max_eq_left k.le]
    have he : μ*h=L*(1-p) := by
      unfold p
      field_simp
      ring
    obtain ⟨m,q⟩ := progress s x hm hμ hL hh hp he N
    obtain ⟨A,B,C,_⟩ := admissible m.1 hm hμ hL s
    exact ⟨_,m,A,B,C,q⟩

def AtPair (s x : E) (μ L h : ℝ) (N : ℕ) : Set ℝ :=
  {v | ∃ (F : E → WithTop ℝ) (f : E → ℝ) (X : ℕ → E),
     Source.Smooth F μ L ∧ (∀ y, F s ≤ F y) ∧ (∀ y, F y = ↑(f y)) ∧
     Differentiable ℝ f ∧ X 0 = x ∧
     (∀ i < N, X (i+1) = X i - (h/L) • ∇ f (X i)) ∧
     ‖∇ f (X N)‖ = v}

/-- An unconditional lower bound, proved without the submitted theorem. -/
theorem attains (s x : E) (hm : μ ≤ L) (hμ : 0 ≤ μ) (hL : 0 < L)
    (hh : 0 ≤ h) (hh2 : h ≤ 2) (N : ℕ) :
    Source.rhs μ L h ‖x-s‖ N ∈ AtPair s x μ L h N := by
  obtain ⟨t,_,hf,hd,hmin,X,hx,hstep,hg⟩ := exhibits s x hm hμ hL hh hh2 N
  exact ⟨_,_,X,hf,fun y => WithTop.coe_le_coe.mpr (hmin y),
    fun _ => rfl,hd,hx,hstep,hg⟩

/-- Only the upper half requires the conjectured inequality. -/
theorem from_upper (upper : Source.Claim) {d : ℕ} (s x : Space d)
    (hμ : 0 ≤ μ) (hm : μ < L) (hh : 0 ≤ h) (hh2 : h ≤ 2) (N : ℕ) :
    IsGreatest (AtPair s x μ L h N) (Source.rhs μ L h ‖x-s‖ N) := by
  refine ⟨attains s x hm.le hμ (hμ.trans_lt hm) hh hh2 N,?_⟩
  rintro _ ⟨F,f,X,hf,hmin,he,_,hx,hstep,rfl⟩
  obtain ⟨g,eq,_,hub⟩ := upper d N μ L h ‖x-s‖ hμ hm (norm_nonneg _) hh hh2 F s hf hmin
  have id : g = f := funext fun y => WithTop.coe_injective ((eq y).symm.trans (he y))
  rw [id] at hub
  exact hub X (by rw [hx]) hstep

end Referee.Radial
