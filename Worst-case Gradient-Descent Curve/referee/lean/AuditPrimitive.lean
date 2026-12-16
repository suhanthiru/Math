import THG.Transfer
import THG.Balance

/-! A stress test for Appendix B. No p ≤ 1, minimality or convexity needed.
The functions carry the unit-step scaling. The criterion is necessary even
for stationary data on the real line and sufficient on every real inner
product space, including when the lower curvature is negative. -/
noncomputable section
open THG Finset
open scoped RealInnerProductSpace
set_option maxHeartbeats 2600000
namespace Referee
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p r : ℝ} {n : ℕ}

theorem balance_general (hn : 0 < n) (hp : 0 < p)
    (act : |r|^n * a p r n ≤ 1) :
    ∃ R, Balanced p R n ∧ r ≤ R := by
  let s := max (0:ℝ) r
  have hs : 0 ≤ s := le_max_left _ _
  have hrs : r ≤ s := le_max_right _ _
  have gate : s^n * a p s n ≤ 1 := by
    rcases le_total r 0 with hn0|h0
    · simp [s,max_eq_left hn0,zero_pow hn.ne']
    · simpa [s,max_eq_right h0,abs_of_nonneg h0] using act
  have hsp : s ≤ p := by
    by_contra! bad
    have h1 : a p p n ≤ a p s n := by
      unfold a
      linarith only [mul_le_mul_of_nonneg_right bad.le (S_nonneg hp n)]
    have ha : 0 < a p s n := by
      unfold a
      have hs' := S_nonneg hp n
      positivity
    have h2 := (mul_le_mul_of_nonneg_left h1 (pow_pos hp n).le).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le bad.le n) ha.le)
    exact (diagonal hp hn).not_ge (h2.trans gate)
  let F : ℝ → ℝ := fun y => y^n * a p y n
  have cont : Continuous F := by unfold F a; fun_prop
  have top : 1 < F p := diagonal hp hn
  obtain ⟨R,⟨hR,hpR⟩,eq⟩ := intermediate_value_Icc hsp cont.continuousOn
    (show (1:ℝ) ∈ Set.Icc (F s) (F p) from ⟨gate,top.le⟩)
  have rp : R < p := hpR.lt_of_ne (by intro he; rw [he] at eq; linarith)
  have pos : 0 < R := (hs.trans hR).lt_of_ne (by
    intro he
    have hz : F 0 = 0 := by simp [F,zero_pow hn.ne']
    rw [← he,hz] at eq
    norm_num at eq)
  have lt : R < 1 := by
    by_contra! ge
    have ha : 1 < a p R n := by
      unfold a
      linarith only [mul_pos (show 0 < 1+R by linarith) (S_pos hp hn)]
    have hm : 1 < R^n * a p R n :=
      ha.trans_le (le_mul_of_one_le_left (by linarith) (one_le_pow₀ ge))
    exact hm.ne eq.symm
  refine ⟨R,⟨hn,pos,lt,rp,?_⟩,hrs.trans hR⟩
  rw [t,inv_pow,inv_eq_one_div,eq_div_iff (pow_ne_zero _ pos.ne'),mul_comm]
  exact eq

theorem history_general (hn : 0 < n) (hp : 0 < p) (hb : 0 < p+r)
    (act : |r|^n * a p r n ≤ 1)
    {f : E → ℝ} {G : E → E} (hf : Models p r f G)
    (x : ℕ → E) (step : ∀ i, x (i+1) = x i - G (x i)) :
    0 ≤ history p r (f ∘ x) (G ∘ x) n := by
  obtain ⟨R,h,hR⟩ := balance_general hn hp act
  have qi := interp hf hb
  have hq := interp (models_relax hf le_rfl hR) h.b0
  have hist := h.inequality (x := x) (g := G ∘ x) (f := f ∘ x)
    step (fun i j => hq (x i) (x j))
  refine transfer h hb hR ?_ hist
  intro i
  have e1 := qi (x i) (x (i+1))
  have e2 := qi (x (i+1)) (x i)
  simp only [Function.comp_apply]
  rw [step i] at e1 e2 ⊢
  exact contraction hp hb (hR.trans h.rp.le) e1 e2

/-- All contributions of the star edges are kept, even without a minimum. -/
theorem distance_identity (hp : 0 < p)
    {x g : ℕ → E} {f : ℕ → ℝ} (step : ∀ i, x (i+1) = x i-g i) (r : ℝ) (k : ℕ) :
    (1+r)*‖x 0‖^2 =
    (1+r)*t p k*‖x k‖^2 + 2*(p+r)*ws p f k - r*ws p (fun i => ‖g i‖^2) k +
    ws p (fun i => I p r 0 (x i) 0 (g i) 0 (f i)) k := by
  induction k with
  | zero => simp [ws]
  | succ j ih =>
    rw [← t_succ hp j] at ih
    unfold ws at ih ⊢
    simp only [sum_range_succ, step j,show t p (j+1) = w p j from rfl] at ih ⊢
    linarith only [ih,congrArg (fun u => w p j * u) (star_I p r (x j) (g j) (f j))]

theorem primitive_difference (hp : 0 < p)
    {x g : ℕ → E} {f : ℕ → ℝ} (step : ∀ i, x (i+1) = x i-g i) (r : ℝ) (k : ℕ) :
    (1+r)*‖x 0‖^2 -
      (ws p (fun i => I p r 0 (x i) 0 (g i) 0 (f i)) k +
       (1+r)*t p k*‖x k‖^2 + 2*(p+r)*S p k*f k +
       S p k*a p r k*‖g k‖^2) = history p r f g k := by
  unfold history
  linarith only [distance_identity hp (f := f) step r k]

private theorem rin (x y : ℝ) : ⟪x,y⟫ = y*x := by rfl

def qf (r x : ℝ) := (1+r)/2 * x^2
def qg (r x : ℝ) := (1+r)*x
def qx (r : ℝ) (i : ℕ) := (-r)^i

theorem q_models (hb : 0 < p+r) : Models p r (qf r) (qg r) := by
  intro x y
  simp only [qf,qg,Real.norm_eq_abs,sq_abs,rin]
  constructor
  · linarith only [mul_nonneg hb.le (sq_nonneg (x-y))]
  · exact le_of_eq (by ring)

theorem q_steps (r : ℝ) (i : ℕ) : qx r (i+1) = qx r i - qg r (qx r i) := by
  unfold qx qg
  rw [pow_succ]
  ring

theorem obstruction (hp : 0 < p) (r : ℝ) (n : ℕ) :
    history p r (qf r ∘ qx r) (qg r ∘ qx r) n =
      (1+r)*(1-(|r|^n*a p r n)^2) := by
  have star : ∀ x : ℝ, I p r 0 x 0 (qg r x) 0 (qf r x) = 0 := by
    intro x
    simp only [I,qg,qf,Real.norm_eq_abs,smul_eq_mul,sq_abs,rin]
    ring
  have vanish : ws p (fun i => I p r 0 (qx r i) 0 ((qg r ∘ qx r) i) 0
      ((qf r ∘ qx r) i)) n = 0 := by simp [ws,star]
  rw [← primitive_difference hp (x := qx r) (g := qg r ∘ qx r)
    (f := qf r ∘ qx r) (q_steps r) r n,vanish]
  have sqn : ((-r)^n)^2 = (|r|^n)^2 := by
    rw [← abs_pow, sq_abs, pow_right_comm _ n 2, neg_sq,pow_right_comm]
  simp only [Function.comp_apply,qx,qg,qf,pow_zero,Real.norm_eq_abs,sq_abs,
    mul_pow,sqn,t,← S_closed hp,a]
  ring

/-- Exact criterion for *every* stationary run, formulated in the unit-step
variables. Failure is witnessed by one scalar quadratic. -/
theorem history_iff (hn : 0 < n) (hp : 0 < p) (hr : 0 < 1+r) (hb : 0 < p+r) :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
       (f : E → ℝ) (G : E → E), Models p r f G → f 0 = 0 → G 0 = 0 →
       ∀ x : ℕ → E, (∀ i, x (i+1) = x i - G (x i)) →
         0 ≤ history p r (f ∘ x) (G ∘ x) n) ↔ |r|^n * a p r n ≤ 1 := by
  constructor
  · intro every
    have hq := every ℝ (qf r) (qg r) (q_models hb) (by simp [qf]) (by simp [qg])
      (qx r) (q_steps r)
    rw [obstruction hp] at hq
    have he := nonneg_of_mul_nonneg_right hq hr
    nlinarith
  · intro gate E _ _ f G model _ _ x step
    exact history_general hn hp hb gate model x step

#print axioms Referee.history_iff
#print axioms Referee.primitive_difference
end Referee
