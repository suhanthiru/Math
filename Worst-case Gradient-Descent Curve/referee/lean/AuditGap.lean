import THG.Moreau

/-! Complete one-update scope check for the proximal gap in Corollary 7.
The penalty includes λ. A generic two by two quadratic majorization uses
the two possible paths from the last proximal point to the minimizer. -/
noncomputable section
open THG
open scoped RealInnerProductSpace
set_option maxHeartbeats 4300000
namespace Referee.Gap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def H (a b c : ℝ) (u v : E) := a*‖u‖^2 - 2*b*⟪u,v⟫ + c*‖v‖^2

theorem posH {a b c : ℝ} (hc : 0 < c) (hd : 0 ≤ a*c-b^2) (u v : E) :
    0 ≤ H a b c u v := by
  have e : c*H a b c u v = ‖c • v-b • u‖^2+(a*c-b^2)*‖u‖^2 := by
    unfold H
    ip_norm
    ring
  apply nonneg_of_mul_nonneg_right _ hc
  rw [e]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg _))

theorem majorant {a b c U V k l T : ℝ} (hc : 0 < c) (hd : 0 ≤ a*c-b^2)
    (k1 : a*U-b*V=k) (l1 : c*V-b*U=l) (hT : k*U+l*V=T) (x u v : E) :
    2*(k*⟪x,u⟫+l*⟪x,v⟫) - H a b c u v ≤ T*‖x‖^2 := by
  have eq : T*‖x‖^2-(2*(k*⟪x,u⟫+l*⟪x,v⟫) - H a b c u v) =
      H a b c (u-U • x) (v-V • x) := by
    rw [← hT,← k1,← l1]
    unfold H
    ip_norm
    ring
  exact sub_nonneg.mp (eq.symm ▸ posH hc hd _ _)

def expr (A h t : ℝ) (x u v : E) :=
  2*((t*h)*⟪x,u⟫+(1-h)*⟪x,v⟫)-H (2*(A+h)*t) (h+A*t) (A+1) u v

theorem paths {D : Set E} {ψ : E → ℝ} {P : E → E} {s : E} {β t : ℝ}
    (hb : 0 ≤ β) (hc : StrongOn β D ψ) (hp : Prox D ψ P) (hs : s ∈ D)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (x : E) (h : ℝ) :
    let y := x-h • (x-P x)
    2*(ψ (P y)-ψ s) ≤ expr (1+β) h t (x-s) (P x-s) (P y-s) := by
  intro y
  let Q := fun a b : E => -(2*⟪a-P a,b-P a⟫+β*‖b-P a‖^2)
  have ineq (a b : E) (wb : b ∈ D) : 2*(ψ (P a)-ψ b) ≤ Q a b := by
    unfold Q
    linarith only [prox_model hb hc hp a wb]
  have eq :
      expr (1+β) h t (x-s) (P x-s) (P y-s) =
        (1-t)*Q y s+t*(Q y (P x)+Q x s) := by
    generalize e : P y = v
    unfold expr H Q
    rw [e]
    unfold y
    ip_norm
    ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left (ineq y s hs) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (add_le_add (ineq y (P x) (hp x).1) (ineq x s hs)) ht]

def B (A h : ℝ) := A+h
def C (A : ℝ) := A+1
def c (A h : ℝ) := A-(A-1)*h
def d (A h : ℝ) := A^2+c A h
def W (A h : ℝ) := (A+h)^2-A*h^2
def Z (A h : ℝ) := 2*(h-1)*(A+h)^2-(A+1)*h^3
def T (A h : ℝ) :=
  if Z A h ≤ 0 then (c A h)^2/(B A h*d A h) else (h-1)^2/C A

def Cert (A h t U V G : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧
  0 ≤ 2*(A+h)*t*(A+1)-(h+A*t)^2 ∧
  2*(A+h)*t*U-(h+A*t)*V=t*h ∧
  (A+1)*V-(h+A*t)*U=1-h ∧
  t*h*U+(1-h)*V=G

variable {A h : ℝ}

theorem basic (hA : 1 ≤ A) (hh : 0 ≤ h) (h2 : h ≤ 2) :
    0 < B A h ∧ 0 < C A ∧ 0 < W A h ∧ Z A h = (h-1)*W A h-c A h*B A h := by
  have e : W A h = A^2+A*h*(2-h)+h^2 := by unfold W; ring
  have ha : 0 < A := by linarith
  refine ⟨by unfold B; linarith,by unfold C; linarith,?_,?_⟩
  · rw [e]
    have h0 := sub_nonneg.mpr h2
    positivity
  · unfold Z W c B
    ring

theorem left_pos (hA : 1 ≤ A) (hh : 0 ≤ h) (h2 : h ≤ 2) (z : Z A h ≤ 0) :
    0 < c A h ∧ 0 < d A h := by
  obtain ⟨b,_,w,e⟩ := basic hA hh h2
  have pos : 0 < c A h := by
    rcases le_or_gt h 1 with h1|h1
    · unfold c
      linarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr h1)]
    · apply pos_of_mul_pos_left _ b.le
      linarith only [z,e,mul_pos (sub_pos.mpr h1) w]
  exact ⟨pos,by unfold d; positivity⟩

theorem left_cert (hA : 1 ≤ A) (hh : 0 ≤ h) (h2 : h ≤ 2) (z : Z A h ≤ 0) :
    Cert A h (h*c A h/W A h) (W A h/(B A h*d A h)) (c A h/d A h) (T A h) := by
  obtain ⟨b,_,w,_⟩ := basic hA hh h2
  obtain ⟨cp,dp⟩ := left_pos hA hh h2 z
  have ha : 0 < A := by linarith
  rw [T, if_pos z]
  refine ⟨by positivity,(div_le_one w).mpr ?_,?_,?_,?_,?_⟩
  · have e : W A h-h*c A h=A*B A h := by unfold W c B; ring
    linarith only [e,mul_pos ha b]
  · have e : 2*(A+h)*(h*c A h/W A h)*(A+1)-(h+A*(h*c A h/W A h))^2 =
        h*B A h*d A h*(-Z A h)/(W A h)^2 := by
      field_simp
      unfold Z d W B c
      ring
    rw [e]
    have := neg_nonneg.mpr z
    positivity
  all_goals
    field_simp
    simp only [d,W,B,c]
    ring

theorem right_pos (hA : 1 ≤ A) (hh : 0 ≤ h) (z : 0 ≤ Z A h) :
    1 < h := by
  by_contra! hn
  have ha : 0 < A := by linarith
  unfold Z at z
  by_cases eq : h = 0
  · subst h
    norm_num at z
    nlinarith
  have hp : 0 < h := hh.lt_of_ne (Ne.symm eq)
  linarith only [z, mul_nonpos_of_nonpos_of_nonneg (show 2*(h-1) ≤ 0 by linarith)
    (sq_nonneg (A+h)),show 0 < (A+1)*h^3 by positivity]

theorem right_cert (hA : 1 ≤ A) (hh : 0 ≤ h) (h2 : h ≤ 2) (z : 0 < Z A h) :
    Cert A h (h*(h-1)/B A h) 0 ((1-h)/C A) (T A h) := by
  obtain ⟨b,cp,_,_⟩ := basic hA hh h2
  have h1 := sub_pos.mpr (right_pos hA hh z.le)
  rw [T, if_neg z.not_ge]
  refine ⟨by positivity,(div_le_one b).mpr ?_,?_,?_,?_,?_⟩
  · unfold B
    nlinarith
  · have e : 2*(A+h)*(h*(h-1)/B A h)*(A+1)-(h+A*(h*(h-1)/B A h))^2 =
        h*C A*Z A h/(B A h)^2 := by
      field_simp
      unfold Z C B
      ring
    rw [e]
    positivity
  all_goals
    field_simp
    simp only [B,C]
    ring

theorem coeff_nonneg (hA : 1 ≤ A) (hh : 0 ≤ h) (h2 : h ≤ 2) : 0 ≤ T A h := by
  obtain ⟨b,cp,_,_⟩ := basic hA hh h2
  unfold T
  split
  · rename_i z
    have dp := (left_pos hA hh h2 z).2
    positivity
  · positivity

theorem upper {D : Set E} {ψ : E → ℝ} {P : E → E} {s x : E} {β R : ℝ}
    (hb : 0 ≤ β) (hc : StrongOn β D ψ) (hp : Prox D ψ P) (hs : s ∈ D)
    (hx : ‖x-s‖ ≤ R) (hh : 0 ≤ h) (h2 : h ≤ 2) :
    2*(ψ (P (x-h • (x-P x)))-ψ s) ≤ T (1+β) h*R^2 := by
  have hA : 1 ≤ 1+β := by linarith
  have witness : ∃ t U V, Cert (1+β) h t U V (T (1+β) h) := by
    rcases le_or_gt (Z (1+β) h) 0 with z|z
    · exact ⟨_,_,_,left_cert hA hh h2 z⟩
    · exact ⟨_,_,_,right_cert hA hh h2 z⟩
  obtain ⟨t,U,V,ht,ht',det,u,v,e⟩ := witness
  refine (paths hb hc hp hs ht ht' x h).trans ?_
  exact (majorant (by linarith : 0 < 1+β+1) det u v e _ _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (coeff_nonneg hA hh h2))

#print axioms Referee.Gap.left_cert
#print axioms Referee.Gap.right_cert
#print axioms Referee.Gap.upper
end Referee.Gap
