import Reduction

/-!
Second variation on a support. A weighted list models any finite number
of observations and signed coefficients, with repetitions allowed.
-/
namespace Tetrahedron
open Lean.Grind Std
variable {K V : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

/-- A signed linear functional on test functions, without normalization. -/
structure Measure (V K : Type) [Field K] where
  run : (V → K) → K
  add : ∀ f g, run (fun i => f i + g i) = run f + run g
  smul : ∀ t f, run (fun i => t * f i) = t * run f

def Law.measure (x : Law V K) : Measure V K where
  run := x.avg
  add := x.add
  smul := x.smul

namespace Measure
section
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def combine (a : K) (u : Measure V K) (b : K) (v : Measure V K) : Measure V K where
  run f := a * u.run f + b * v.run f
  add f g := by simp only [Measure.add]; grind
  smul t f := by simp only [Measure.smul]; grind

theorem zero (u : Measure V K) : u.run (fun _ => 0) = 0 := by
  have h := u.add (fun _ => 0) (fun _ => 0)
  have e : (fun _ : V => (0:K) + 0) = (fun _ => 0) := by funext; grind
  rw [e] at h
  grind

/-- Integration against Σ zᵢ δ_(yᵢ) for a list of pairs (yᵢ,zᵢ). -/
def atoms (zs : List (V × K)) : Measure V K where
  run f := total (fun a => a.2 * f a.1) zs
  add f g := by
    have e : (fun a : V × K => a.2 * (f a.1 + g a.1)) =
        (fun a => a.2 * f a.1 + a.2 * g a.1) := by funext; grind
    rw [e, total_add]
  smul t f := by
    have e : (fun a : V × K => a.2 * (t * f a.1)) =
        (fun a => t * (a.2 * f a.1)) := by funext; grind
    rw [e, total_mul]

def Commutes (u v : Measure V K) :=
  ∀ f : V → V → K, u.run (fun i => v.run (f i)) = v.run (fun j => u.run (fun i => f i j))

theorem atoms_comm (u : Measure V K) (zs : List (V × K)) : Commutes u (atoms zs) := by
  intro f
  unfold atoms
  induction zs with
  | nil => simp only [total, zero]
  | cons a zs ih =>
    dsimp only at ih ⊢
    simp only [total, add, smul, ih]

theorem combine_comm (u v w : Measure V K) (a b : K)
    (hv : Commutes u v) (hw : Commutes u w) :
    Commutes u (combine a v b w) := by
  intro f
  simp only [combine, add, smul, hv f, hw f]

def mass (zs : List (V × K)) : K := total Prod.snd zs

end

def center (x : Law V K) (zs : List (V × K)) :=
  combine 1 (atoms zs) (-mass zs) x.measure

def variation (x : Law V K) (zs : List (V × K)) (t : K) :=
  combine 1 x.measure t (center x zs)

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem law_comm (x : Law V K) : Commutes x.measure x.measure := by
  intro f
  have aux (ys : List V) :
      total (fun a => x.weight a * x.avg (f a)) ys =
      x.avg (fun b => total (fun a => x.weight a * f a b) ys) := by
    induction ys with
    | nil => simp only [total, Law.const]
    | cons a ys ih => simp only [total, Law.add, Law.smul, ih]
  exact aux x.support

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem centered_comm (x : Law V K) (zs : List (V × K)) :
    Commutes x.measure (center x zs) :=
  combine_comm _ _ _ _ _ (atoms_comm _ _) (law_comm x)

end Measure

namespace Kernel
open Measure

variable (G : Kernel V K)
section
omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def form (u v w : Measure V K) : K :=
  u.run fun i => v.run fun j => w.run (G.A i j)

theorem first (a b : K) (u v q r : Measure V K) :
    G.form (combine a u b v) q r = a * G.form u q r + b * G.form v q r := rfl

theorem second (a b : K) (u v q r : Measure V K) :
    G.form q (combine a u b v) r = a * G.form q u r + b * G.form q v r := by
  simp only [form, combine, Measure.add, Measure.smul]

theorem third (a b : K) (u v q r : Measure V K) :
    G.form q r (combine a u b v) = a * G.form q r u + b * G.form q r v := by
  simp only [form, combine, Measure.add, Measure.smul]

theorem swapFirst (u v w : Measure V K) (h : Commutes u v) :
    G.form u v w = G.form v u w := by
  have e (i j : V) : G.A i j = G.A j i := funext (fun k =>
    (G.rotate i j k).trans (G.swap j k i))
  unfold form
  rw [h (fun i j => w.run (G.A i j))]
  apply congrArg v.run; funext j; apply congrArg u.run; funext i
  rw [e i j]

theorem swapLast (w u v : Measure V K) (h : Commutes u v) :
    G.form w u v = G.form w v u := by
  unfold form
  apply congrArg w.run; funext i
  rw [h (G.A i)]
  apply congrArg v.run; funext j; apply congrArg u.run; funext k
  rw [G.swap i k j]

theorem pair_identity (u v : Measure V K) (h : Commutes u v) (t : K) :
    let a := combine 1 u t v
    let b := combine 1 u (-t) v
    G.form a a a + G.form b b b =
      2 * G.form u u u + 6 * t * t * G.form v v u := by
  have h1 := G.swapFirst u v v h
  have h2 := G.swapLast v u v h
  simp only [first, second, third]
  grind

end

def pair (x : Law V K) (zs : List (V × K)) : K :=
  total (fun a => a.2 * total (fun b => b.2 * G.co x a.1 b.1) zs) zs

theorem linear_identity (x : Law V K) (hm : G.TransferMax x) (zs : List (V × K)) :
    G.form (atoms zs) x.measure x.measure = G.p x * mass zs := by
  change total (fun a => a.2 * G.degree x a.1) zs = G.p x * total Prod.snd zs
  have e : (fun a : V × K => a.2 * G.degree x a.1) =
      (fun a => G.p x * a.2) := by
    funext a
    rw [G.stationary x hm]
    grind
  rw [e, total_mul]

theorem center_identity (x : Law V K) (hm : G.TransferMax x) (zs : List (V × K)) :
    G.form (center x zs) (center x zs) x.measure =
      G.pair x zs - G.p x * (mass zs)^2 := by
  have eq : G.form (atoms zs) (atoms zs) x.measure = G.pair x zs := rfl
  have p_eq : G.form x.measure x.measure x.measure = G.p x := rfl
  unfold center
  rw [G.first, G.second, G.second, G.swapFirst x.measure (atoms zs) _ (atoms_comm _ _),
    G.linear_identity x hm, eq, p_eq]
  grind

def perturbed (x : Law V K) (zs : List (V × K)) (t : K) :=
  G.form (variation x zs t) (variation x zs t) (variation x zs t)

/-- The second derivative test only needs two evaluations at opposite
    displacements. The linear and cubic terms cancel exactly. -/
theorem hessian (x : Law V K) (hm : G.TransferMax x)
    (zs : List (V × K)) (t : K) (ht : 0 < t)
    (hp : G.perturbed x zs t ≤ G.p x)
    (hn : G.perturbed x zs (-t) ≤ G.p x) :
    G.pair x zs ≤ G.p x * (mass zs)^2 := by
  have h := G.pair_identity x.measure (center x zs) (centered_comm x zs) t
  change G.perturbed x zs t + G.perturbed x zs (-t) =
    2 * G.p x + 6 * t * t * G.form (center x zs) (center x zs) x.measure at h
  rw [G.center_identity x hm] at h
  have pos := OrderedRing.mul_pos (show 0 < (6:K) * t by grind) ht
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
  grind

end Kernel

/-! From a maximizing probability functional to the two-point test.
    On a finite support a positive normalized linear functional is the
    same as a probability vector, by expansion in singleton indicators. -/

def Law.full (x : Law V K) : Prop := ∀ i, i ∈ x.support

theorem Law.dom (x : Law V K) (hx : x.full) (f : V → K) (hf : ∀ i, 0 ≤ f i) (i : V) :
    x.weight i * f i ≤ x.avg f := by
  let w (j : V) := x.weight j * f j
  have hw (j : V) : 0 ≤ w j := by
    have := x.pos j
    exact OrderedRing.mul_nonneg (by grind) (hf j)
  have h (ys : List V) (hi : i ∈ ys) : w i ≤ total w ys := by
    induction ys with
    | nil => contradiction
    | cons a ys ih =>
      rw [total]
      rcases List.mem_cons.mp hi with he | he
      · have := total_nonneg hw ys
        rw [he]
        grind
      · have := ih he
        have := hw a
        grind
  exact h _ (hx i)

namespace Measure

def Probability (u : Measure V K) :=
  u.run (fun _ => 1) = 1 ∧ ∀ f : V → K, (∀ i, 0 ≤ f i) → 0 ≤ u.run f

def Dominated (x : Law V K) (u : Measure V K) :=
  ∃ c, 0 < c ∧ ∀ f : V → K, (∀ i, 0 ≤ f i) →
    -(c * x.avg f) ≤ u.run f ∧ u.run f ≤ c * x.avg f

private theorem majorant (z : K) (v : K) (hv : 0 ≤ v) :
    -((z^2 + 1)*v) ≤ z*v ∧ z*v ≤ (z^2 + 1)*v := by
  have h1 := OrderedRing.sq_nonneg (a := z-1)
  have h2 := OrderedRing.sq_nonneg (a := z+1)
  have h3 := OrderedRing.sq_nonneg (a := z)
  have hr := OrderedRing.mul_le_mul_of_nonneg_right (show z ≤ z^2 + 1 by grind) hv
  have hl := OrderedRing.mul_le_mul_of_nonneg_right (show -(z^2 + 1) ≤ z by grind) hv
  grind

private theorem pos_inv (v : K) (hv : 0 < v) : 0 < v⁻¹ := by
  have h0 : v ≠ 0 := by grind
  have h1 := Field.inv_mul_cancel h0
  apply LinearOrder.lt_of_not_le
  intro h
  have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ v by grind)
  grind

theorem atoms_dominated (x : Law V K) (hx : x.full) (zs : List (V × K)) :
    Dominated x (atoms zs) := by
  induction zs with
  | nil =>
    refine ⟨1, by grind, ?_⟩
    intro f hf
    have := x.nonneg hf
    simp only [atoms, total]
    grind
  | cons a zs ih =>
    obtain ⟨c, hc, hd⟩ := ih
    have hsq := OrderedRing.sq_nonneg (a := a.2)
    have hz : 0 < a.2^2 + 1 := by grind
    have hw := x.pos a.1
    let b := (a.2^2 + 1) * (x.weight a.1)⁻¹
    have hb : 0 < b := OrderedRing.mul_pos hz (pos_inv _ hw)
    refine ⟨c + b, by grind, ?_⟩
    intro f hf
    have hd' := hd f hf
    have hv := OrderedRing.mul_le_mul_of_nonneg_left (x.dom hx f hf a.1)
      (show 0 ≤ b by grind)
    have eq : b * (x.weight a.1 * f a.1) = (a.2^2 + 1) * f a.1 := by
      have h0 : x.weight a.1 ≠ 0 := by grind
      have := Field.inv_mul_cancel h0
      unfold b
      grind
    rw [eq] at hv
    have := majorant a.2 (f a.1) (hf a.1)
    change _ ≤ a.2 * f a.1 + (atoms zs).run f ∧
        a.2 * f a.1 + (atoms zs).run f ≤ _
    grind

theorem center_dominated (x : Law V K) (hx : x.full) (zs : List (V × K)) :
    Dominated x (center x zs) := by
  obtain ⟨c, hc, hd⟩ := atoms_dominated x hx zs
  have hsq := OrderedRing.sq_nonneg (a := mass zs)
  refine ⟨c + (mass zs)^2 + 1, by grind, ?_⟩
  intro f hf
  have hd' := hd f hf
  have := majorant (mass zs) (x.avg f) (x.nonneg hf)
  simp only [center, combine, Law.measure]
  grind

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem center_zero (x : Law V K) (zs : List (V × K)) :
    (center x zs).run (fun _ => 1) = 0 := by
  have h : (atoms zs).run (fun _ => 1) = mass zs := by
    unfold atoms mass
    dsimp only
    have eq : (fun a : V × K => a.2 * 1) = Prod.snd := by funext; grind
    rw [eq]
  change 1 * (atoms zs).run (fun _ => 1) + -mass zs * x.avg (fun _ => 1) = 0
  rw [h, Law.const]
  grind

theorem feasible (x : Law V K) (hx : x.full) (zs : List (V × K)) :
    ∃ t, 0 < t ∧ Probability (variation x zs t) ∧ Probability (variation x zs (-t)) := by
  obtain ⟨c, hc, hd⟩ := center_dominated x hx zs
  have hp := pos_inv c hc
  have h0 : c ≠ 0 := by grind
  have h1 := Field.inv_mul_cancel h0
  have norm (t : K) : (variation x zs t).run (fun _ => 1) = 1 := by
    change 1 * x.avg (fun _ => 1) + t * (center x zs).run (fun _ => 1) = 1
    rw [Law.const, center_zero]
    grind
  have bounds (f : V → K) (hf : ∀ i, 0 ≤ f i) :
      0 ≤ (variation x zs c⁻¹).run f ∧ 0 ≤ (variation x zs (-c⁻¹)).run f := by
    have hp' : 0 ≤ c⁻¹ := by grind
    have hlo := OrderedRing.mul_le_mul_of_nonneg_left (hd f hf).1 hp'
    have hhi := OrderedRing.mul_le_mul_of_nonneg_left (hd f hf).2 hp'
    have he : c⁻¹ * (c * x.avg f) = x.avg f := by grind
    have hn : c⁻¹ * -(c * x.avg f) = -x.avg f := by grind
    rw [he] at hhi
    rw [hn] at hlo
    change 0 ≤ 1 * x.avg f + c⁻¹ * (center x zs).run f ∧
      0 ≤ 1 * x.avg f + -c⁻¹ * (center x zs).run f
    grind
  exact ⟨c⁻¹, hp, ⟨norm _, fun f hf => (bounds f hf).1⟩,
    ⟨norm _, fun f hf => (bounds f hf).2⟩⟩

end Measure

namespace Kernel

open Measure
variable (G : Kernel V K)

def Maximum (x : Law V K) : Prop :=
  ∀ u : Measure V K, Probability u → G.form u u u ≤ G.p x

theorem transfers (x : Law V K) (hx : x.full) (hm : G.Maximum x) :
    G.TransferMax x := by
  intro i j t ht hti
  let u : Measure V K := {
    run := move x i j t
    add := fun f g => by unfold move; rw [Law.add]; grind
    smul := fun s f => by unfold move; rw [Law.smul]; grind }
  apply hm u
  constructor
  · change x.avg (fun _ => 1) + t * (1 - 1) = 1
    rw [Law.const]
    grind
  · intro f hf
    have h1 := x.dom hx f hf i
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right hti (hf i)
    have h3 := OrderedRing.mul_nonneg (show 0 ≤ t by grind) (hf j)
    change 0 ≤ x.avg f + t * (f j - f i)
    grind

/-- At a simplex maximum, on its positive support, the centered codegree
    matrix for every finite list of observations is negative semidefinite. -/
theorem hessian_max (x : Law V K) (hx : x.full) (hm : G.Maximum x)
    (zs : List (V × K)) :
    G.pair x zs ≤ G.p x * (mass zs)^2 := by
  obtain ⟨t, ht, hp, hn⟩ := feasible x hx zs
  exact G.hessian x (G.transfers x hx hm) zs t ht (hm _ hp) (hm _ hn)

end Kernel
end Tetrahedron

#print axioms Tetrahedron.Kernel.hessian_max
