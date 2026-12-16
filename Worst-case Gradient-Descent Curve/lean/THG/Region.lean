import THG.Joint
import THG.Pair

/-! A sharp two-criterion theorem on the progress branch. -/
noncomputable section
set_option maxHeartbeats 3400000
open scoped RealInnerProductSpace
namespace THG
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem terminal_region {κ h R : ℝ} {n : ℕ} {f : E → ℝ} {g : E → E}
    (hf : SmoothSC κ 1 f g) (hk : 0 ≤ κ) (hk1 : κ < 1)
    (hh : 0 < h) (hn : 0 < n) (hp : 0 < 1-κ*h)
    (act : |h-1|^n ≤ prog (1-κ*h) (h-1) n)
    {s x : E} (hmin : ∀ y, f s ≤ f y) (hx : ‖x-s‖ ≤ R) :
    let y := run h g x n
    Region (a (1-κ*h) (h-1) n) (κ/(1-κ)) R ‖g y‖ (f y-f s) := by
  let y := run h g x n
  have gs := stationary hf.curv zero_lt_one hmin
  obtain ⟨lo,hi⟩ := last_slacks hf.curv hk1 gs y
  have b := joint_one hf.curv hk hk1 hh hn hp act (x := x) hmin
  have b' := le_trans b (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have comp := convert_budget (n := n) (v := y-s) (g := g y) (φ := f y-f s) hk1 hp hi b'
  have ha : 0 < a (1-κ*h) (h-1) n := by
    unfold a
    rw [show 1+(h-1)=h by ring]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hh.le (S_nonneg hp _))
  have high : 2*(f y-f s)-‖g y‖^2 ≤ 2*‖g y‖*‖y-s-g y‖-κ/(1-κ)*‖y-s-g y‖^2 := by
    apply hi.trans
    linarith only [real_inner_le_norm (g y) (y-s-g y)]
  exact scalar_compare ha (div_nonneg hk (sub_pos.mpr hk1).le)
    ((norm_nonneg _).trans hx) (norm_nonneg _) (norm_nonneg _) lo high comp

/-- Every allowed scalar pair occurs on the same one-parameter family of
piecewise-quadratic objectives. This direction needs no active-branch test. -/
theorem realize_region {κ h R q φ : ℝ} {n : ℕ} (hk : 0 ≤ κ) (hk1 : κ < 1)
    (hh : 0 ≤ h) (hp : 0 < 1-κ*h)
    (member : Region (a (1-κ*h) (h-1) n) (κ/(1-κ)) R q φ) :
    ∃ τ x : ℝ, 0 ≤ τ ∧ SmoothSC κ 1 (huber κ 1 τ) (dhuber κ 1 τ) ∧
      (∀ y, huber κ 1 τ 0 ≤ huber κ 1 τ y) ∧ ‖x-0‖ ≤ R ∧
      ‖dhuber κ 1 τ (run h (dhuber κ 1 τ) x n)‖ = q ∧
      huber κ 1 τ (run h (dhuber κ 1 τ) x n) - huber κ 1 τ 0 = φ := by
  obtain ⟨hq,z,hz,cap,hzq,hval⟩ := member
  let p := 1-κ*h
  let d := fun j => a p (h-1) j
  let τ := q-κ/(1-κ)*z
  have b := sub_pos.mpr hk1
  have ht : 0 ≤ τ := sub_nonneg.mpr hzq
  have htq : τ ≤ q := sub_le_self _ (mul_nonneg (div_nonneg hk b.le) hz)
  have hd (j : ℕ) : 1 ≤ d j := by
    unfold d a
    rw [show 1+(h-1)=h by ring]
    exact le_add_of_nonneg_right (mul_nonneg hh (S_nonneg hp _))
  have outside (j : ℕ) : τ ≤ z+d j*q := by
    have hq1 := mul_le_mul_of_nonneg_right (hd j) hq
    linarith only [hq1,hz,htq]
  let x := z+d n*q
  let X := run h (dhuber κ 1 τ) x
  have path : ∀ i ≤ n, X i = z+d (n-i)*q := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      set j := n-(i+1)
      have e : X i = z+d (j+1)*q := by
        rw [ih (by omega),show n-i = j+1 by omega]
      have relation : p*d (j+1) = p+(h-1)+d j := a_succ hp (h-1) j
      have step : X (i+1) = X i-h*dhuber κ 1 τ (X i) := rfl
      rw [step,e,huber_outer ht (outside _)]
      change _ = z+d j*q
      calc
        _ = z+(p*d (j+1)-(p+(h-1)))*q := by
          unfold p τ
          field_simp
          ring
        _ = _ := by rw [relation]; ring
  have last : X n = z+q := by rw [path n le_rfl,Nat.sub_self]; simp [d]
  have outer : τ ≤ z+q := by linarith
  have join : clip τ (z+q) = τ := by
    rw [clip,min_eq_right outer,max_eq_right (by linarith)]
  have zero : huber κ 1 τ 0 = 0 := by
    simp [huber,clip,min_eq_left ht,max_eq_right (neg_nonpos.mpr ht)]
  refine ⟨τ,x,ht,(huber_curv hk1.le ht).smooth hk zero_lt_one,
    huber_min hk hk1.le ht,?_,?_,?_⟩
  · rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg (ht.trans (outside n))]
    exact cap
  · change ‖dhuber κ 1 τ (X n)‖ = q
    rw [last,huber_outer ht outer,show κ*(z+q)+(1-κ)*τ=q by unfold τ; field_simp; ring,
      Real.norm_eq_abs,abs_of_nonneg hq]
  · change huber κ 1 τ (X n) - huber κ 1 τ 0 = φ
    rw [last,zero,sub_zero,huber,join]
    have eq : φ = (q^2+2*q*z-κ/(1-κ)*z^2)/2 := by linarith only [hval]
    rw [eq]
    unfold τ
    field_simp
    ring

end THG
