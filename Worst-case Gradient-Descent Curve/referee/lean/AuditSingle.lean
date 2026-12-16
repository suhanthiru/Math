import AuditRate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
One directed inequality can matter. Fixed planar data for three updates,
h = 3/2. The parameter interval crosses the branch switch. This is a
counterexample to a relaxation and cannot be interpolated at all five points.
-/
noncomputable section
open scoped RealInnerProductSpace
set_option maxHeartbeats 6000000
namespace Referee.Single

abbrev V := Space 2
def vec (x y : ℝ) : V := WithLp.toLp 2 (fun i => if i = 0 then x else y)

structure Jet where
  x : V
  g : V
  f : ℝ

/-- Samples 0,...,3 and the minimizer at index 4. -/
def A : Fin 5 → Jet
  | 0 => ⟨vec 153 (-107),vec 22 (-59),6236⟩
  | 1 => ⟨vec 120 (-37/2),vec 39 11,3109⟩
  | 2 => ⟨vec (123/2) (-35),vec 21 (-20),1431⟩
  | 3 => ⟨vec 30 (-5),vec 17 (-16),294⟩
  | 4 => ⟨vec 0 0,vec 0 0,0⟩

def Q (k : ℝ) (a b : Jet) : ℝ :=
  2*(a.f-b.f-⟪b.g,a.x-b.x⟫) - ‖a.g-b.g‖^2 -
  k/(1-k)*‖(a.x-b.x)-(a.g-b.g)‖^2

private theorem coords (k x y g h X Y G H f F : ℝ) :
    Q k ⟨vec x y,vec g h,f⟩ ⟨vec X Y,vec G H,F⟩ =
      2*(f-F-(G*(x-X)+H*(y-Y))) - ((g-G)^2+(h-H)^2) -
      k/(1-k)*(((x-X)-(g-G))^2+((y-Y)-(h-H))^2) := by
  simp [Q,vec,PiLp.inner_apply,EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  ring

private theorem norm_sq (x y : ℝ) : ‖vec x y‖^2 = x^2+y^2 := by
  simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,vec,Real.norm_eq_abs,sq_abs]

private theorem update (x y g h : ℝ) :
    vec x y - (3/2:ℝ) • vec g h = vec (x-3/2*g) (y-3/2*h) := by
  ext i
  by_cases hi : i = 0 <;> simp [vec,hi]

private theorem antitone {k l : ℝ} (h : k ≤ l) (hl : l < 1) (a b : Jet) :
    Q l a b ≤ Q k a b := by
  have h1 : 0 < 1-l := by linarith
  have h2 : 0 < 1-k := by linarith
  have cmp : k/(1-k) ≤ l/(1-l) := (div_le_div_iff₀ h2 h1).mpr (by linarith)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right cmp (sq_nonneg _)) _

private theorem retained (i j : Fin 5) (h : i ≠ j) (w : ¬(i = 3 ∧ j = 1)) :
    0 < Q (5/39) (A i) (A j) := by
  fin_cases i <;> fin_cases j
  all_goals first | exact (h rfl).elim | exact (w ⟨rfl,rfl⟩).elim | norm_num [A,coords]

theorem signs {k : ℝ} (hk : 16/125 ≤ k) (hk' : k ≤ 5/39) :
    (∀ i j : Fin 5, i ≠ j → ¬ (i = 3 ∧ j = 1) → 0 < Q k (A i) (A j)) ∧
    Q k (A 3) (A 1) < 0 := by
  refine ⟨fun i j h w => lt_of_lt_of_le (retained i j h w)
    (antitone hk' (by norm_num) _ _),?_⟩
  exact lt_of_le_of_lt (antitone hk (by linarith) _ _) (by norm_num [A,coords])

def prog (p : ℝ) : ℝ := p^3/(p^3+3/2*(1+p+p^2))

theorem straddle :
    prog (1-16/125*(3/2)) > 1/8 ∧ prog (1-5/39*(3/2)) < 1/8 := by
  norm_num [prog]

private theorem prog_mono {p c : ℝ} (hp : 0 < p) (hm : p ≤ c) : prog p ≤ prog c := by
  have hc := hp.trans_le hm
  unfold prog
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have w : 0 ≤ 3/2*(c-p)*(c^2+c*p+p^2+p*c*(p+c)+p^2*c^2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hm)) (by positivity)
  linarith only [w]

theorem envelope {k : ℝ} (hk : 16/125 ≤ k) (hk' : k ≤ 5/39) (R : ℝ) (hR : 0 ≤ R) :
    answer k 1 (3/2) R 3 ≤ R*(2060602/16479727) := by
  have h := polynomial_matches (μ:=k) (L:=1) (h:=3/2) (R:=R) (N:=3)
    (by decide) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num)
  rw [← h]
  unfold polynomial
  simp only [div_one,one_mul]
  apply mul_le_mul_of_nonneg_left _ hR
  apply max_le
  · let p := 1-k*(3/2)
    have hp : 0 < p := by unfold p; linarith
    have hm : p ≤ 101/125 := by unfold p; linarith
    have ub : prog p ≤ 2060602/16479727 :=
      (prog_mono hp hm).trans (by norm_num [prog])
    simpa [Finset.sum_range_succ,prog,p] using ub
  · norm_num

/-- Every off-diagonal inequality but Q₃₁ is strictly satisfied and the
gradient norm violates the rate. No objective can realize these data. -/
theorem violation {k : ℝ} (hk : 16/125 ≤ k) (hk' : k ≤ 5/39) :
    (A 4).x = 0 ∧ (A 4).g = 0 ∧ (A 4).f = 0 ∧
    (A 1).x = (A 0).x - (3/2:ℝ) • (A 0).g ∧
    (A 2).x = (A 1).x - (3/2:ℝ) • (A 1).g ∧
    (A 3).x = (A 2).x - (3/2:ℝ) • (A 2).g ∧
    (∀ i j : Fin 5, i ≠ j → ¬ (i = 3 ∧ j = 1) → 0 < Q k (A i) (A j)) ∧
    Q k (A 3) (A 1) < 0 ∧
    answer k 1 (3/2) ‖(A 0).x‖ 3 < ‖(A 3).g‖ := by
  have hz : vec 0 0 = 0 := by ext i; simp [vec]
  refine ⟨hz,hz,rfl,?_,?_,?_,(signs hk hk').1,(signs hk hk').2,?_⟩
  · norm_num [A,update]
  · norm_num [A,update]
  · norm_num [A,update]
  have nx : ‖(A 0).x‖^2 = 34858 := by norm_num [A,norm_sq]
  have ng : ‖(A 3).g‖^2 = 545 := by norm_num [A,norm_sq]
  refine lt_of_le_of_lt (envelope hk hk' _ (norm_nonneg _)) ?_
  have st : (‖(A 0).x‖ * (2060602/16479727))^2 < ‖(A 3).g‖^2 := by
    rw [mul_pow,nx,ng]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) st

#print axioms Referee.Single.straddle
#print axioms Referee.Single.signs
#print axioms Referee.Single.envelope
#print axioms Referee.Single.violation
end Referee.Single
