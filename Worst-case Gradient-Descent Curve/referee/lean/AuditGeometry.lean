import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Independent geometric checks of Appendix C. The set D can be any
convex face through d in the affine hyperplane normal to d. The theorem
about widths uses maximizers/minimizers as hypotheses, with no smooth
optimization or extension theorem imported. -/
noncomputable section
open scoped RealInnerProductSpace
set_option maxHeartbeats 2000000
namespace Referee.Face
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def K (D : Set E) : Set E := {z | ∃ v ∈ D, ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ z = l • v}
def Y (d : E) (M : ℝ) : Set E := {y | ∃ s : ℝ, 0 ≤ s ∧ s ≤ M ∧ y = s • d}
def lo (x z : E) := ⟪z,x⟫ - ‖z‖^2/2
def hi (d x y : E) := ⟪d,y⟫ + ‖x-y‖^2/2

variable {D : Set E} {d x c z y : E} {M : ℝ}

theorem nonneg (normal : ∀ v ∈ D, ⟪d-v,d⟫ = 0)
    (hz : z ∈ K D) (hy : y ∈ Y d M) : 0 ≤ ⟪d-z,y⟫ := by
  obtain ⟨v,hv,l,_,hl,rfl⟩ := hz
  obtain ⟨s,hs,_,rfl⟩ := hy
  have he := normal v hv
  rw [inner_sub_left] at he
  rw [real_inner_smul_right,inner_sub_left,real_inner_smul_left,← sub_eq_zero.mp he,
    real_inner_self_eq_norm_sq]
  apply mul_nonneg hs
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg ‖d‖)]

/-- Every point of K+Y has a representation in K or D+Y with zero penalty. -/
theorem decompose (hc : Convex ℝ D) (hd : d ∈ D) (normal : ∀ v ∈ D, ⟪d-v,d⟫ = 0)
    (hz : z ∈ K D) (hy : y ∈ Y d M) :
    ∃ z' ∈ K D, ∃ y' ∈ Y d M, z+y = z'+y' ∧ (y'=0 ∨ z' ∈ D) ∧ ⟪d-z',y'⟫ = 0 := by
  obtain ⟨v,hv,l,hl,hl1,rfl⟩ := hz
  obtain ⟨s,hs,hs1,rfl⟩ := hy
  by_cases h : l+s ≤ 1
  · have mem : l • v + s • d ∈ K D := by
      by_cases h0 : l+s = 0
      · refine ⟨d,hd,0,le_rfl,zero_le_one,?_⟩
        rw [show l=0 by linarith,show s=0 by linarith]
        simp
      have pos : 0 < l+s := lt_of_le_of_ne (add_nonneg hl hs) (Ne.symm h0)
      have sum : l/(l+s)+s/(l+s)=1 := by rw [← add_div,div_self h0]
      have m := hc hv hd (div_nonneg hl pos.le) (div_nonneg hs pos.le) sum
      refine ⟨_,m,l+s,pos.le,h,?_⟩
      rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h0,mul_div_cancel₀ _ h0]
    exact ⟨_,mem,0,⟨0,le_rfl,hs.trans hs1,by simp⟩,by simp,Or.inl rfl,by simp⟩
  · let v' := l • v + (1-l) • d
    have hv' : v' ∈ D := hc hv hd hl (sub_nonneg.mpr hl1) (by ring)
    have mem : v' ∈ K D := ⟨v',hv',1,zero_le_one,le_rfl,by simp⟩
    refine ⟨_,mem,(l+s-1) • d,⟨_,by linarith,by linarith,rfl⟩,?_,Or.inr hv',?_⟩
    · unfold v'
      module
    · rw [real_inner_smul_right,normal v' hv',mul_zero]

theorem separation (d x z y : E) :
    hi d x y - lo x z = ‖x-(z+y)‖^2/2 + ⟪d-z,y⟫ := by
  unfold hi lo
  rw [show x-(z+y) = x-y-z by module,norm_sub_sq_real (x-y),inner_sub_left,
    inner_sub_left,real_inner_comm x z,real_inner_comm y z]
  ring

/-- Norm and value gaps between the two optimizing envelopes. -/
theorem widths (hc : Convex ℝ D) (hd : d ∈ D) (normal : ∀ v ∈ D, ⟪d-v,d⟫ = 0)
    (hz : z ∈ K D) (hy : y ∈ Y d M)
    (bestL : ∀ v ∈ K D, lo x v ≤ lo x z) (bestU : ∀ w ∈ Y d M, hi d x y ≤ hi d x w)
    (hc0 : ∃ v ∈ K D, ∃ w ∈ Y d M, c = v+w)
    (near : ∀ v ∈ K D, ∀ w ∈ Y d M, ‖x-c‖ ≤ ‖x-(v+w)‖) :
    hi d x y - lo x z = ‖x-c‖^2/2 ∧ ‖(x-y)-z‖ = ‖x-c‖ := by
  obtain ⟨a,ha,b,hb,hc'⟩ := hc0
  obtain ⟨a',ha',b',hb',eq,_,ortho⟩ := decompose hc hd normal ha hb
  have ev := separation d x a' b'
  rw [← eq,← hc',ortho,add_zero] at ev
  have up := bestL a' ha'
  have low := bestU b' hb'
  have width := separation d x z y
  have pen := nonneg normal hz hy
  have fact := pow_le_pow_left₀ (norm_nonneg _) (near z hz y hy) 2
  constructor
  · linarith only [ev,up,low,width,pen,fact]
  · rw [show x-y-z = x-(z+y) by module]
    exact le_antisymm (le_of_sq_le_sq (by linarith only [ev,up,low,width,pen])
      (norm_nonneg _)) (near _ hz _ hy)

/-- Two candidate gradients at one point obey a diameter bound if they
are cocoercive with the same contact gradient at c. -/
theorem diameter (x c u v w : E)
    (hu : ‖u-w‖^2 ≤ ⟪u-w,x-c⟫) (hv : ‖v-w‖^2 ≤ ⟪v-w,x-c⟫) :
    ‖u-v‖ ≤ ‖x-c‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have sq := sq_nonneg ‖(u-w)+(v-w)-(x-c)‖
  rw [show u-v=(u-w)-(v-w) by module,norm_sub_sq_real]
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_left] at sq
  linarith only [hu,hv,sq]

#print axioms Referee.Face.decompose
#print axioms Referee.Face.widths
#print axioms Referee.Face.diameter
end Referee.Face
