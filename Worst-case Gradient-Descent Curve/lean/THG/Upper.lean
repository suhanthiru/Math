import THG.Transfer
import THG.Balance

/-! The upper bound in Hilbert spaces (no completeness assumption is used). -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped RealInnerProductSpace
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem unit_upper {p r : ℝ} {n : ℕ} (hn : 0 < n) (hp : p ≤ 1)
    (hb : 0 < p+r) (hr : r < 1)
    {f : E → ℝ} {G : E → E} (hf : Models p r f G) (f0 : f 0 = 0) (g0 : G 0 = 0)
    (x : ℕ → E) (step : ∀ i, x (i+1) = x i-G (x i)) :
    ‖G (x n)‖ ≤ rate p r n*((1+r)*‖x 0‖) := by
  have hr0 : 0 < 1+r := by linarith
  have qi := interp hf hb
  have low := qi (x n) 0
  rw [f0,g0] at low
  have star : ∀ i, 0 ≤ I p r 0 (x i) 0 (G (x i)) 0 (f (x i)) := by
    intro i
    simpa only [f0,g0] using qi 0 (x i)
  obtain ⟨gf,gx⟩ := terminal hp hb hr0 low (star n)
  have vpos := mul_nonneg hr0.le (norm_nonneg (x 0))
  rcases select hn hp hb hr with ⟨R,h,hR⟩ | ⟨P,h,hP⟩
  · have hq := interp (models_relax hf le_rfl hR) h.b0
    have hist := h.inequality (x := x) (g := fun i => G (x i)) (f := fun i => f (x i))
      step (fun i j => hq (x i) (x j))
    have dec : ∀ i, ‖G (x (i+1))‖^2 ≤ p^2*‖G (x i)‖^2 := by
      intro i
      have e1 := qi (x i) (x (i+1))
      have e2 := qi (x (i+1)) (x i)
      rw [step i] at e1 e2 ⊢
      exact contraction h.p0 hb (hR.trans h.rp.le) e1 e2
    have H := transfer h hb hR dec hist
    have left := joint h.p0 hb hr0 (x := x) (g := fun i => G (x i))
      (f := fun i => f (x i)) step star H gf gx
    rw [← prog_eq h.p0] at left
    exact left.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) vpos)
  · have hq := interp (models_relax hf hP le_rfl) h.b0
    have hist := h.inequality (x := x) (g := fun i => G (x i)) (f := fun i => f (x i))
      step (fun i j => hq (x i) (x j))
    have star' : ∀ i, 0 ≤ I P r 0 (x i) 0 (G (x i)) 0 (f (x i)) := by
      intro i
      simpa only [f0,g0] using hq 0 (x i)
    have right := joint h.p0 h.b0 hr0 (x := x) (g := fun i => G (x i))
      (f := fun i => f (x i)) step star' hist gf gx
    exact right.trans (mul_le_mul_of_nonneg_right h.rate_right vpos)

/-- Class in the physical units of the question. g is the supplied gradient. -/
def Curv (μ L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  ∀ x y, μ*‖x-y‖^2 ≤ 2*(f x - f y - ⟪g y,x-y⟫) ∧
          2*(f x - f y - ⟪g y,x-y⟫) ≤ L*‖x-y‖^2

theorem Curv.relaxed {μ L m H : ℝ} {f : E → ℝ} {g : E → E}
    (hf : Curv μ L f g) (hm : m ≤ μ) (hH : L ≤ H) :
    Models (1-m) (H-1) f g := by
  intro x y
  obtain ⟨l,u⟩ := hf x y
  rw [sub_sub_cancel, show 1+(H-1)=H by ring]
  exact ⟨(mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans l,
    u.trans (mul_le_mul_of_nonneg_right hH (sq_nonneg _))⟩

theorem stationary {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : Curv μ L f g) (hL : 0 < L) {s : E} (hmin : ∀ x, f s ≤ f x) :
    g s = 0 := by
  let z := s - L⁻¹ • g s
  have u := (hf z s).2
  have he : 2*⟪g s,z-s⟫ + L*‖z-s‖^2 = -‖g s‖^2/L := by
    dsimp [z]
    ip_norm
    field_simp
    ring
  have hl : 0 ≤ -‖g s‖^2/L := by linarith [hmin z]
  have hs : ‖g s‖^2 = 0 := le_antisymm (by
    have := (le_div_iff₀ hL).mp hl
    linarith) (sq_nonneg _)
  simpa using hs

theorem coco {μ L : ℝ} {f : E → ℝ} {g : E → E} (hf : Curv μ L f g)
    (hμ : 0 ≤ μ) (hL : 0 < L) {s : E} (gs : g s = 0) (x : E) :
    ‖g x‖^2 ≤ L*⟪g x,x-s⟫ := by
  have qi := interp (hf.relaxed hμ le_rfl) (by linarith)
  have v := add_nonneg (qi x s) (qi s x)
  rw [pair_I,gs] at v
  unfold V U at v
  simp only [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
    real_inner_smul_right,inner_zero_left,inner_zero_right,
    real_inner_comm] at v ⊢
  linarith

theorem initial {μ L : ℝ} {f : E → ℝ} {g : E → E} (hf : Curv μ L f g)
    (hμ : 0 ≤ μ) (hL : 0 < L) {s : E} (gs : g s = 0) (x : E) :
    ‖g x‖ ≤ L*‖x-s‖ := by
  have v := (coco hf hμ hL gs x).trans (mul_le_mul_of_nonneg_left
    (real_inner_le_norm (g x) (x-s)) hL.le)
  by_contra! hc
  have pos : 0 < ‖g x‖ := (mul_nonneg hL.le (norm_nonneg _)).trans_lt hc
  linarith only [v,mul_lt_mul_of_pos_left hc pos]

theorem equal_curv {L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : Curv L L f g) {s : E} (gs : g s = 0) (x : E) :
    g x = L • (x-s) := by
  have v := interp (hf.relaxed le_rfl (show L ≤ L+1 by linarith)) (by linarith) x s
  unfold I at v
  rw [gs,inner_zero_left,sub_zero,sub_zero,sub_sub_cancel] at v
  have u := (hf x s).2
  rw [gs,inner_zero_left,sub_zero] at u
  have hsq : ‖g x-L • (x-s)‖^2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    linarith only [v,u]
  exact sub_eq_zero.mp (by simpa using hsq)

theorem rescale {μ L h : ℝ} {f : E → ℝ} {g : E → E} (hf : Curv μ L f g)
    (hL : 0 < L) (hh : 0 < h) (s : E) :
    Models (1-μ/L*h) (h-1) (fun y => (h/L)*(f (y+s)-f s))
      (fun y => (h/L) • g (y+s)) := by
  intro x y
  obtain ⟨l,u⟩ := hf (x+s) (y+s)
  rw [add_sub_add_right_eq_sub] at l u
  rw [real_inner_smul_left]
  have hpos := div_pos hh hL
  have eq : h/L*L = h := div_mul_cancel₀ _ hL.ne'
  constructor
  · rw [show μ/L*h = (h/L)*μ by ring]
    linarith only [mul_le_mul_of_nonneg_left l hpos.le]
  · linarith only [mul_le_mul_of_nonneg_left u hpos.le,
      congrArg (fun z => z*‖x-y‖^2) eq]

end THG
