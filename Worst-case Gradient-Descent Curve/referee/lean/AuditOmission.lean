import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
The relaxed interpolation test discards every edge 0 → j with 2 ≤ j ≤ N.
The formulas use Cartesian pairs, their dot product and squared Euclidean norm.
Only the relaxation fails. No interpolating objective is claimed for these data.
-/
noncomputable section
set_option maxHeartbeats 3000000
namespace Referee.Omission

def G (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => G p n + p^n

def S (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1+S p n)/p

theorem shift {p : ℝ} (hp : 0 < p) (n : ℕ) : p^n*S p n = G p n := by
  induction n with
  | zero => simp [G,S]
  | succ n ih =>
    rw [S,G,pow_succ,← ih]
    field_simp
    ring

private theorem geo_nn {p : ℝ} (hp : 0 < p) (n : ℕ) : 0 ≤ S p n := by
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [S]
    positivity

private theorem majorant {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (n : ℕ) (hn : 3 ≤ n) :
    G p (n+1) < (1+3*p/5)^n := by
  have w : 1 ≤ 1+3*p/5 := by linarith
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [G]
    have h3 : p^3 ≤ p^1 := pow_le_pow_of_le_one hp.le hp1 (by decide)
    nlinarith only [hp,h3,sq_nonneg p]
  | succ j hj ih =>
    have y : 1+p ≤ (1+3*p/5)^j :=
      le_trans (by nlinarith only [hp,sq_nonneg p] : 1+p ≤ (1+3*p/5)^2)
        (pow_le_pow_right₀ w (by omega))
    have z : p^(j+1) ≤ p^2 := pow_le_pow_of_le_one hp.le hp1 (by omega)
    rw [G,pow_succ (1+3*p/5)]
    nlinarith only [ih,z,hp,mul_le_mul_of_nonneg_left y hp.le,
      mul_le_mul_of_nonneg_left hp1 hp.le]

private theorem comparison {p u : ℝ} {n : ℕ} (hp : 0 < p) (hp1 : p ≤ 1) (hu : 1 < u)
    (hn : 2 ≤ n) (bal : u^(n+1) = G p (n+1+1) + (p/u)*G p (n+1)) :
    G p (n+1) < u^n := by
  have hu0 : 0 < u := by linarith
  let A := G p (n+1)
  have e : (u * u^n) * u = u*G p (n+1+1) + p*A := by
    rw [← pow_succ',bal]
    unfold A
    field_simp
  by_contra! hx
  have ha : 0 < A := (pow_pos hu0 _).trans_le hx
  have h' : u*G p (n+1+1) ≤ (u^2-p)*A := by
    have i : u^2 * u^n ≤ u^2 * A := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    linarith only [i,e]
  have h0 : u+p < u^2 := by
    rw [G] at h'
    change u*(A+p^(n+1)) ≤ (u^2-p)*A at h'
    apply lt_of_mul_lt_mul_right _ ha.le
    linarith only [h',mul_pos hu0 (pow_pos hp (n+1))]
  have bound : 1+3*p/5 < u := by
    by_contra! oh
    have le := mul_le_mul_of_nonneg_right oh (show 0 ≤ u-1 by linarith)
    have le' := mul_le_mul_of_nonneg_left oh hp.le
    nlinarith only [le,le',h0,hp,mul_le_mul_of_nonneg_left hp1 hp.le]
  rcases eq_or_lt_of_le hn with he|hh
  · subst n
    have f : A = 1+p+p^2 := by norm_num [A,G]
    have f' : G p (2+1+1) = (1+p)*(1+p^2) := by norm_num [G]; ring
    rw [f'] at h'
    have i : u^2-p ≤ 1+p^2 := by
      change u^2 ≤ A at hx
      linarith only [hx,f]
    have j : u*(1+p) ≤ A := by
      apply le_of_mul_le_mul_right _ (show 0 < 1+p^2 by positivity)
      linarith only [h',mul_le_mul_of_nonneg_right i ha.le]
    nlinarith only [mul_lt_mul_of_pos_right bound (show 0 < 1+p by positivity),
      j,f,hp,mul_le_mul_of_nonneg_left hp1 hp.le]
  · exact (majorant hp hp1 n hh).not_ge
      ((pow_le_pow_left₀ (by positivity) bound.le n).trans hx)

theorem margin {p r : ℝ} {N : ℕ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hr : 0 < r) (hrp : r < p) (hn : 3 ≤ N)
    (bal : r^N*(1+(1+r)*S p N) = 1) :
    (p/r)*S p N < 1+(1+r)*S p N := by
  cases N with
  | zero => omega
  | succ n =>
    let u := p/r
    have hu : 1 < u := (one_lt_div hr).mpr hrp
    have hu0 : 0 < u := by linarith
    have uv : p/u = r := by unfold u; field_simp
    have eq : u^(n+1) = p^(n+1)*(1+(1+r)*S p (n+1)) := by
      unfold u
      rw [div_pow,div_eq_iff (pow_ne_zero _ hr.ne')]
      linear_combination -p^(n+1)*bal
    have h : u^(n+1) = G p (n+1+1) + p/u*G p (n+1) := by
      rw [uv,G,← shift hp (n+1),eq]
      ring
    have good := comparison hp hp1 hu (by omega : 2 ≤ n) h
    apply lt_of_mul_lt_mul_left _ (pow_nonneg hp.le (n+1))
    change p^(n+1)*(u*S p (n+1)) < _
    rw [← eq,pow_succ' u]
    rw [mul_left_comm,shift hp]
    exact mul_lt_mul_of_pos_left good hu0

abbrev Plane := ℝ × ℝ

def dot (u v : Plane) : ℝ := u.1*v.1 + u.2*v.2

def sq (u : Plane) : ℝ := dot u u

structure Datum where
  w : Plane
  t : Plane

def pos (d : Datum) : Plane := d.w + d.t

def grad (k : ℝ) (d : Datum) : Plane :=
  (k*d.w.1+d.t.1,k*d.w.2+d.t.2)

def val (k : ℝ) (d : Datum) : ℝ :=
  k/2*sq (pos d) + (1-k)*(dot d.t d.w + sq d.t/2)

/-- The directed interpolation slack in raw variables, multiplied by 1-k. -/
def raw (k : ℝ) (i j : Datum) : ℝ :=
  let x := pos i-pos j
  let g := grad k i-grad k j
  (1-k)*(2*(val k i-val k j-dot (grad k j) x)-k*sq x) -
    sq (g.1-k*x.1,g.2-k*x.2)

theorem reduced (k : ℝ) (i j : Datum) :
    raw k i j = 2*(1-k)^2 * dot (i.t-j.t) i.w := by
  simp only [raw,val,pos,grad,sq,dot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
  ring

def start (p r α η : ℝ) (N : ℕ) : Datum :=
  ⟨((1+r)*S p N-r*η, r*η*α), (1-p*η, 1+p*η*α)⟩

def tail (p r : ℝ) (N i : ℕ) : Datum :=
  ⟨((1+r)*S p (N-i), 0), (1, (-r)^i)⟩

def origin : Datum := ⟨(0,0),(0,0)⟩

def data (p r α η : ℝ) (N i : ℕ) : Datum :=
  if i = 0 then start p r α η N else tail p r N i

def step (h k : ℝ) (i j : Datum) : Prop :=
  (pos j).1 = (pos i).1-h*(grad k i).1 ∧
  (pos j).2 = (pos i).2-h*(grad k i).2

variable {p r α η k : ℝ} {N : ℕ}

theorem follows (hp : 0 < p) (link : p = 1-k*(1+r))
    (α η : ℝ) (i : ℕ) (hi : i < N) :
    step (1+r) k (data p r α η N i) (data p r α η N (i+1)) := by
  have e : N-i = N-(i+1)+1 := by omega
  have recterm : p*S p (N-i) = 1+S p (N-(i+1)) := by
    rw [e,S]
    field_simp
  rcases Nat.eq_zero_or_pos i with eq|posi
  · subst i
    simp only [Nat.sub_zero] at recterm
    simp [step,data,start,tail,pos,grad]
    constructor
    · linear_combination -(1+r)*recterm + ((1+r)*S p N-r*η)*link
    · linear_combination r*η*α*link
  · simp only [step,data,if_neg posi.ne',if_neg (Nat.succ_ne_zero i),tail,pos,grad,
      Prod.fst_add,Prod.snd_add]
    constructor
    · linear_combination -(1+r)*recterm + (1+r)*S p (N-i)*link
    · rw [pow_succ]; ring

private theorem visible (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r)
    (hn : 0 < N) (ha : 0 < α) (he : 0 < η) (he1 : η < 1) :
    ∀ i, 0 ≤ dot (data p r α η N i).t (data p r α η N i).w := by
  intro i
  by_cases hi : i = 0
  · have HS : 1 ≤ S p N := by
      cases N with
      | zero => omega
      | succ n =>
        rw [S]
        exact (le_div_iff₀ hp).mpr (by linarith only [geo_nn hp n,hp1])
    have lp : 0 < 1-p*η := by nlinarith
    have lr : 0 < (1+r)*S p N-r*η := by
      linarith only [mul_lt_mul_of_pos_left he1 hr,
        mul_le_mul_of_nonneg_left HS (show 0 ≤ 1+r by positivity)]
    simp only [data,if_pos hi,start,dot]
    positivity
  · simp only [data,if_neg hi,tail,dot,one_mul,mul_zero,add_zero]
    exact mul_nonneg (by positivity) (geo_nn hp _)

private theorem peel {a b : ℝ} (ha : 0 < a) : a*b < 0 ↔ b < 0 :=
  ⟨fun h => lt_of_not_ge (fun hb => h.not_ge (mul_nonneg ha.le hb)),
    fun h => mul_neg_of_pos_of_neg ha h⟩

theorem missing (hp : 0 < p) (hr : 0 < r) (hr1 : r < 1)
    (hα : r*α=p*S p N) (ha : 0 < α) (he : 0 < η)
    (small : p*η*(1+α^2) < α*r*(1-r)) (hk : k < 1) (i j : ℕ) :
    raw k (data p r α η N i) (data p r α η N j) < 0 ↔ i = 0 ∧ 2 ≤ j := by
  have k1 : 0 < 1-k := sub_pos.mpr hk
  rw [reduced,peel (by positivity : 0 < 2*(1-k)^2)]
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · simp [hj,dot]
    have e : dot ((data p r α η N 0).t-(data p r α η N j).t) (data p r α η N 0).w =
        r*η*(p*η*(1+α^2)-α*(r+(-r)^j)) := by
      simp only [data,if_true,if_neg hj,start,tail,dot,Prod.fst_sub,Prod.snd_sub]
      linear_combination (1+r)*η*hα
    rw [e,peel (mul_pos hr he)]
    by_cases h2 : 2 ≤ j
    · have hab : |(-r)^j| ≤ r^2 := by
        rw [abs_pow,abs_neg,abs_of_pos hr]
        exact pow_le_pow_of_le_one hr.le hr1.le h2
      have bd : r*(1-r) ≤ r+(-r)^j := by linarith only [(abs_le.mp hab).1]
      have hneg : p*η*(1+α^2)-α*(r+(-r)^j) < 0 := by
        linarith only [small,mul_le_mul_of_nonneg_left bd ha.le]
      exact iff_of_true hneg ⟨rfl,h2⟩
    · have hj1 : j = 1 := by omega
      rw [hj1,pow_one,add_neg_cancel,mul_zero,sub_zero]
      exact iff_of_false (not_lt_of_ge (by positivity)) (by omega)
  · have nn : 0 ≤ dot ((data p r α η N i).t - (data p r α η N j).t)
                          (data p r α η N i).w := by
      by_cases hj : j = 0
      · simp [data,hi,hj,dot,tail,start]
        have hs := geo_nn hp (N-i)
        positivity
      · simp [data,hi,hj,dot,tail]
    exact iff_of_false nn.not_gt (fun h => hi h.1)

theorem excess (hp : 0 < p) (hr : 0 < r) (hn : 0 < N)
    (bal : r^N*(1+(1+r)*S p N) = 1)
    (he : 0 < η)
    (eps : (p+r)*η*(1+α^2) < 1+(1+r)*S p N-α) (k : ℝ) :
    (r^N)^2*sq (pos (data p r α η N 0)) < sq (grad k (data p r α η N N)) := by
  let a := 1+(1+r)*S p N
  let b := p+r
  have hb : 0 < b := add_pos hp hr
  have key : sq (pos (data p r α η N 0)) =
      a^2+1+b*η*(b*η*(1+α^2)-2*(a-α)) := by
    simp only [data,if_true,pos,start,sq,dot,Prod.fst_add,Prod.snd_add,a,b]
    ring
  have last : sq (grad k (data p r α η N N)) = 1+(r^N)^2 := by
    simp [data,hn.ne',tail,grad,sq,dot,S]
    rw [← pow_two,← pow_mul,mul_comm N,pow_mul,neg_sq,← pow_mul,mul_comm 2,pow_mul]
  have eq : (r^N)^2*(a^2+1) = 1+(r^N)^2 := by
    rw [mul_add,← mul_pow,show r^N*a=1 from bal]
    ring
  have rng : 0 < b*η*(1+α^2) := by positivity
  change b*η*(1+α^2) < a-α at eps
  have neg := mul_neg_of_pos_of_neg (mul_pos hb he)
    (show b*η*(1+α^2)-2*(a-α) < 0 by linarith only [eps,rng])
  rw [last,← eq,key]
  exact mul_lt_mul_of_pos_left (add_lt_of_neg_right _ neg) (by positivity)

/-- The hypotheses give the two normalized parameters at a positive
crossing. All directed interpolation tests except exactly the discarded
ones pass. The radius in the strict squared comparison is the length of
the actual first sample. -/
theorem strict_relaxation (hk : 0 ≤ k) (hk1 : k < 1)
    (hr : 0 < r) (hr1 : r < 1) (link : p = 1-k*(1+r)) (hrp : r < p)
    (hn : 3 ≤ N) (bal : r^N*(1+(1+r)*S p N) = 1) :
    ∃ D : ℕ → Datum,
      (∀ i < N, step (1+r) k (D i) (D (i+1))) ∧
      (∀ i ≤ N, 0 ≤ raw k (D i) origin ∧ 0 ≤ raw k origin (D i)) ∧
      (∀ i ≤ N, ∀ j ≤ N, raw k (D i) (D j) < 0 ↔ i = 0 ∧ 2 ≤ j) ∧
      (r^N)^2*sq (pos (D 0)) < sq (grad k (D N)) := by
  have hp : 0 < p := hr.trans hrp
  have hp1 : p ≤ 1 := by rw [link]; exact sub_le_self _ (by positivity)
  have hn0 : 0 < N := by omega
  let α := (p/r) * S p N
  have hpS : 0 < S p N := by
    cases N with
    | zero => omega
    | succ m =>
      have := geo_nn hp m
      rw [S]
      positivity
  have ha : 0 < α := by unfold α; positivity
  have hα : r*α=p*S p N := by unfold α; field_simp
  have amt : 0 < 1+(1+r)*S p N-α := sub_pos.mpr (margin hp hp1 hr hrp hn bal)
  let u := (1+(1+r)*S p N-α)/((p+r)*(1+α^2))
  let v := α*r*(1-r)/(p*(1+α^2))
  have hu : 0 < u := div_pos amt (by positivity)
  have hv : 0 < v := div_pos (mul_pos (mul_pos ha hr) (sub_pos.mpr hr1)) (by positivity)
  obtain ⟨η,he,below⟩ := exists_between (lt_min (show (0:ℝ) < 1 by norm_num) (lt_min hu hv))
  obtain ⟨he1,rest⟩ := lt_min_iff.mp below
  obtain ⟨heu,hev⟩ := lt_min_iff.mp rest
  have small : p*η*(1+α^2) < α*r*(1-r) := by
    rw [mul_comm p η,mul_assoc]
    exact (lt_div_iff₀ (by positivity : 0 < p*(1+α^2))).mp hev
  have eps : (p+r)*η*(1+α^2) < 1+(1+r)*S p N-α := by
    rw [mul_comm (p+r) η,mul_assoc]
    exact (lt_div_iff₀ (by positivity : 0 < (p+r)*(1+α^2))).mp heu
  refine ⟨data p r α η N,fun i hi => follows hp link α η i hi,?_,
    fun i _ j _ => missing hp hr hr1 hα ha he small hk1 i j,
    excess hp hr hn0 bal he eps k⟩
  intro i _
  rw [reduced,reduced]
  constructor
  · have h0 : origin.t = (0:Plane) := rfl
    rw [h0,sub_zero]
    exact mul_nonneg (by positivity) (visible hp hp1 hr hn0 ha he he1 i)
  · simp [dot,origin]

#print axioms Referee.Omission.margin
#print axioms Referee.Omission.reduced
#print axioms Referee.Omission.follows
#print axioms Referee.Omission.missing
#print axioms Referee.Omission.excess
#print axioms Referee.Omission.strict_relaxation
end Referee.Omission
