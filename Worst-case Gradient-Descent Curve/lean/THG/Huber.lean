import THG.Upper

/-! Exact one-dimensional examples.  The clipping representation avoids
case distinctions at the join of the two quadratic pieces. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped RealInnerProductSpace
namespace THG

def clip (τ x : ℝ) := max (-τ) (min x τ)

def huber (μ L τ x : ℝ) := μ*x^2/2 + (L-μ)*(x*clip τ x-(clip τ x)^2/2)
def dhuber (μ L τ x : ℝ) := μ*x + (L-μ)*clip τ x

theorem clip_range {τ : ℝ} (ht : 0 ≤ τ) (x : ℝ) :
    -τ ≤ clip τ x ∧ clip τ x ≤ τ :=
  ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem clip_proj {τ : ℝ} (ht : 0 ≤ τ) (x y : ℝ) :
    0 ≤ (x-clip τ x)*(clip τ x-clip τ y) := by
  obtain ⟨lo,hi⟩ := clip_range ht y
  rcases le_total x (-τ) with l|l
  · have e : clip τ x = -τ := max_eq_left ((min_le_left _ _).trans l)
    rw [e]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr l) (sub_nonpos.mpr lo)
  rcases le_total x τ with u|u
  · have e : clip τ x = x := by rw [clip,min_eq_left u,max_eq_right l]
    simp [e]
  · have e : clip τ x = τ := by rw [clip,min_eq_right u,max_eq_right (by linarith)]
    rw [e]
    exact mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr hi)

theorem rin (x y : ℝ) : ⟪x,y⟫ = y*x := rfl

theorem huber_curv {μ L τ : ℝ} (hμL : μ ≤ L) (ht : 0 ≤ τ) :
    Curv μ L (huber μ L τ) (dhuber μ L τ) := by
  intro x y
  simp only [Real.norm_eq_abs, sq_abs,rin,huber,dhuber]
  constructor
  · have h := mul_nonneg (sub_nonneg.mpr hμL)
      (add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (clip_proj ht x y))
        (sq_nonneg (clip τ x-clip τ y)))
    linarith only [h]
  · have h := mul_nonneg (sub_nonneg.mpr hμL)
      (add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (clip_proj ht y x))
        (sq_nonneg (x-y-(clip τ x-clip τ y))))
    linarith only [h]

theorem huber_min {μ L τ : ℝ} (hμ : 0 ≤ μ) (hμL : μ ≤ L) (ht : 0 ≤ τ) (x : ℝ) :
    huber μ L τ 0 ≤ huber μ L τ x := by
  have e : dhuber μ L τ 0 = 0 := by
    simp [dhuber,clip,min_eq_left ht,max_eq_right (neg_nonpos.mpr ht)]
  have v := (huber_curv hμL ht x 0).1
  rw [e,inner_zero_left] at v
  linarith only [v,mul_nonneg hμ (sq_nonneg ‖x-(0:ℝ)‖)]

theorem huber_outer {τ x : ℝ} (ht : 0 ≤ τ) (hx : τ ≤ x) (μ L : ℝ) :
    dhuber μ L τ x = μ*x+(L-μ)*τ := by
  rw [dhuber,clip,min_eq_right hx,max_eq_right (by linarith)]

end THG
