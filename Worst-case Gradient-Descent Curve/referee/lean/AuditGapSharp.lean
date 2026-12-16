import AuditBoundary
import AuditGap

/-! The same ray penalty proves attainment on both sides of the one-step
gap switch. Its initial point has opposite sign on the first branch. -/
noncomputable section
open THG Referee.Boundary
set_option maxHeartbeats 4600000
namespace Referee.Gap

def Outcome (β h R : ℝ) : Set ℝ :=
  {w | ∃ (D : Set ℝ) (ψ P : ℝ → ℝ) (s x : ℝ),
    IsClosed {z : ℝ × ℝ | z.1 ∈ D ∧ ψ z.1 ≤ z.2} ∧
    StrongOn β D ψ ∧ Prox D ψ P ∧ s ∈ D ∧ (∀ y ∈ D, ψ s ≤ ψ y) ∧
    ‖x-s‖ ≤ R ∧ 2*(ψ (P (x-h • (x-P x)))-ψ s) = w}

variable {A h R : ℝ}

theorem ray_left (hA : 1 ≤ A) (hh : 0 ≤ h) (h2 : h ≤ 2) (z : Z A h ≤ 0) (hr : 0 ≤ R) :
    T A h*R^2 ∈ Outcome (A-1) h R := by
  obtain ⟨b,_,w,_⟩ := basic hA hh h2
  obtain ⟨cp,dp⟩ := left_pos hA hh h2 z
  have ha : 0 < A := by linarith
  have hb := sub_nonneg.mpr hA
  let τ := c A h^2/(B A h*d A h)*R
  let u := W A h/(B A h*d A h)*R
  let v := c A h/d A h*R
  have ht : 0 ≤ τ := by unfold τ; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  let P := prox (A-1) τ
  refine ⟨Set.Iic 0,cost (A-1) τ,P,0,-R,ray_closed _ _,ray_strong _ _,
    ray_prox hb _,Set.right_mem_Iic,ray_min hb ht,by simp [Real.norm_eq_abs,abs_of_nonneg hr],?_⟩
  have u0 : P (-R) = -u := by
    have eq : (-R+τ)/(1+(A-1)) = -u := by
      rw [show 1+(A-1)=A by ring]
      unfold u τ
      field_simp
      simp only [B,d,W,c]
      ring
    unfold P prox
    rw [eq,min_eq_right (neg_nonpos.mpr hu)]
  have v0 : P (-R-h*(-R-(-u))) = -v := by
    have eq : (-R-h*(-R-(-u))+τ)/(1+(A-1)) = -v := by
      rw [show 1+(A-1)=A by ring]
      unfold u τ v
      field_simp
      simp only [B,d,W,c]
      ring
    unfold P prox
    rw [eq,min_eq_right (neg_nonpos.mpr hv)]
  rw [u0,smul_eq_mul,v0,T,if_pos z]
  unfold cost τ v
  field_simp
  simp only [B,d,c]
  ring

theorem ray_right (hA : 1 ≤ A) (hh : 0 ≤ h) (z : 0 < Z A h) (hr : 0 ≤ R) :
    T A h*R^2 ∈ Outcome (A-1) h R := by
  have h1 := sub_pos.mpr (right_pos hA hh z.le)
  have hb := sub_nonneg.mpr hA
  have a := attained_large hb hr h1.le
  dsimp only at a
  obtain ⟨strong,prox0,closed0,mini,dist,val⟩ := a
  rw [show 1+(h-1) = h by ring] at val
  refine ⟨Set.Iic 0,_,_,0,R,closed0,strong,prox0,Set.right_mem_Iic,mini,dist,?_⟩
  rw [val,T,if_neg z.not_ge]
  unfold C
  rw [show 2+(A-1)=A+1 by ring]
  have ha : 0 < A+1 := by linarith
  field_simp

/-- Maximum of twice the scaled objective gap after one relaxed proximal
update on the real line. The upper bound Gap.upper is dimension-free. -/
theorem sharp {β : ℝ} (hb : 0 ≤ β) (hh : 0 ≤ h) (h2 : h ≤ 2) (hr : 0 ≤ R) :
    IsGreatest (Outcome β h R) (T (1+β) h*R^2) := by
  have hA : 1 ≤ 1+β := by linarith
  constructor
  · have win : T (1+β) h*R^2 ∈ Outcome (1+β-1) h R := by
      rcases le_or_gt (Z (1+β) h) 0 with z|z
      · exact ray_left hA hh h2 z hr
      · exact ray_right hA hh z hr
    simpa only [show 1+β-1=β by ring] using win
  · rintro _ ⟨D,F,P,s,x,_,sc,prox0,hs,_,dist,rfl⟩
    exact upper hb sc prox0 hs dist hh h2

theorem identity (A h : ℝ) : C A*c A h^2-B A h*d A h*(h-1)^2 = -h*Z A h := by
  unfold C B d c Z
  ring

theorem coincide (hA : 1 ≤ A) (hh : 0 ≤ h) (h2 : h ≤ 2) (z : Z A h = 0) :
    T A h = (h-1)^2/C A := by
  obtain ⟨b,cp,_,_⟩ := basic hA hh h2
  have dp := (left_pos hA hh h2 z.le).2
  have e := identity A h
  rw [z,mul_zero] at e
  rw [T,if_pos z.le,div_eq_div_iff (mul_pos b dp).ne' cp.ne']
  linarith only [e]

#print axioms Referee.Gap.sharp
#print axioms Referee.Gap.coincide
end Referee.Gap
