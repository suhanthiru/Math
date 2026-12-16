import Eliminate
import ScalarFlow

/-! Bounded-state proof of the balanced interpolation inequality.
There are no products of edge weights and no summation by parts. A pair
of affine lower estimates for future interpolation tests advances by one
step, at which time we forget the entire earlier list of tests. -/
noncomputable section
set_option maxHeartbeats 3600000
open scoped RealInnerProductSpace
namespace CheckGD
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p r : ℝ} {n i : ℕ} {Z : ℕ → Jet E}

def account (p r : ℝ) (Z : ℕ → Jet E) (j : ℕ) :=
  ∑ i ∈ Finset.range j, pay p (i+1)*(2*(p+r)*(Z i).f-r*‖(Z i).g‖^2)

def history (p r : ℝ) (Z : ℕ → Jet E) (j : ℕ) :=
  account p r Z j - 2*(p+r)*S p j*(Z j).f - S p j*A p r j*‖(Z j).g‖^2

def budget (p r : ℝ) (Z : ℕ → Jet E) (j : ℕ) :=
  2*(1+r)*account p r Z j - 4*(p+r)*(A p r j-1)*(Z j).f +
  2*(A p r j-(pay r j)^2)*‖(Z j).g‖^2

omit [InnerProductSpace ℝ E] in
theorem advance_budget (p r : ℝ) (Z : ℕ → Jet E) (i : ℕ) :
    budget p r Z (i+1) = budget p r Z i +
    increment p r (A p r i) (pay r i) (A p r (i+1)) (pay r (i+1)) (Z i) (Z (i+1)) := by
  unfold budget account increment A
  rw [Finset.sum_range_succ,S_succ]
  ring

/-- Values l, m bound the two orientations. The vector v has
the same ambient space as each gradient. -/
def Ready (p r : ℝ) (Z : ℕ → Jet E) (n i : ℕ) : Prop :=
  let a := A p r i
  let t := pay r i
  let α := turn a t
  ∃ (v : E) (l m : ℝ),
    (a = t → v = 0 ∧ l = 0 ∧ m = 0) ∧
    (∀ k ≤ n, 0 ≤ l+(α*(1+t))*slack p r (Z i) (Z k)+2*⟪v,U p (Z i) (Z k)⟫) ∧
    (∀ k ≤ n, 0 ≤ m+(α*(a-1))*slack p r (Z k) (Z i)+
      2*⟪v-(a-t) • (Z i).g,V r (Z i) (Z k)⟫) ∧
    2*(a+t)*⟪v,(Z i).g⟫+(A p r (i+1)-1)*l+(pay r (i+1)-1)*m ≤ budget p r Z i

theorem begin_flow (p r : ℝ) (Z : ℕ → Jet E) (n : ℕ) : Ready p r Z n 0 := by
  refine ⟨0,0,0,?_⟩
  simp [budget,account,turn]

theorem advance (B : Balanced p r n) (step : Walk Z n) (ok : Feasible p r Z n)
    (hi : i+1 ≤ n) (prev : Ready p r Z n i) : Ready p r Z n (i+1) := by
  let j := i+1
  have hin : i ≤ n := (Nat.le_succ i).trans hi
  obtain ⟨v,l,m,_,fwd,rev,prevb⟩ := prev
  have α0 := B.turn_pos hi
  have αe := B.turn_link hi
  have hc := A_link B.ppos r i
  have hd := pay_succ B.rpos i
  have hst := step i hi
  obtain ⟨ml,mr⟩ := B.add_mass hin
  let α := turn (A p r j) (pay r j)
  let u := up p r (pay r j) (Z i) (Z j) v
  let d := down p r (A p r i) (pay r i) (A p r j) (Z i) (Z j) v
  let w := push r (pay r j) (Z i) (Z j) v
  have hl : 0 ≤ l+u := by
    unfold u up j
    linarith only [fwd (i+1) hi,mul_nonneg (sub_nonneg.mpr ml) (ok i hin (i+1) hi)]
  have hm : 0 ≤ m+d := by
    unfold d down j
    linarith only [rev (i+1) hi,mul_nonneg (sub_nonneg.mpr mr) (ok (i+1) hi i hin)]
  refine ⟨α • w,α*(l+u),α*(m+d),?_,?_,?_,?_⟩
  · intro ht
    have hz : α = 0 := by unfold α turn j; rw [ht,sub_self,zero_div]
    simp [hz]
  · intro k hk
    exact consume_up v (fwd k hk) (ok i hin k hk) ml α0 (Z j)
  · intro k hk
    exact consume_down v (rev k hk) (ok k hk i hin) mr α0 hst hc hd αe
  · have delta := eliminate hst hc hd v
    obtain ⟨sl,sr⟩ := B.save_mass hi
    rw [advance_budget,real_inner_smul_left]
    have link := congrArg (fun x => x*⟪w,(Z j).g⟫) αe
    have ql := mul_le_mul_of_nonneg_right sl hl
    have qr := mul_le_mul_of_nonneg_right sr hm
    unfold α w
    unfold w at link
    unfold u at ql
    unfold d at qr
    unfold j at *
    linarith only [delta,link,ql,qr,prevb]

theorem balanced_history (B : Balanced p r n) (step : Walk Z n) (ok : Feasible p r Z n) :
    0 ≤ history p r Z n := by
  have all (j : ℕ) (hj : j ≤ n) : Ready p r Z n j := by
    induction j with
    | zero => exact begin_flow p r Z n
    | succ i ih => exact advance B step ok hj (ih ((Nat.le_succ i).trans hj))
  obtain ⟨v,l,m,h,_,_,e⟩ := all n le_rfl
  obtain ⟨rfl,rfl,rfl⟩ := h B.tie
  have key : 0 ≤ budget p r Z n := by simpa only [inner_zero_left,mul_zero,zero_add] using e
  have eq : budget p r Z n = 2*(1+r)*history p r Z n := by
    unfold budget history
    rw [← B.tie]
    unfold A
    ring
  rw [eq] at key
  exact nonneg_of_mul_nonneg_right key (by linarith only [B.rpos])

end CheckGD
