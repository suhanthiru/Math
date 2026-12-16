import Sampling
import Hessian

/-!
Six-slot, graph-dependent signed vectors can be used to obtain a
pointwise seven-slot numerator correction and a signed slope correction.
-/
namespace Tetrahedron

open Lean.Grind Std Slot
variable {K V W : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

section
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem total_map (f : V → W) (g : W → K) (xs : List V) :
    total g (xs.map f) = total (fun a => g (f a)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map, total, ih]

theorem total_congr (xs : List V) (f g : V → K) (h : ∀ v, f v = g v) :
    total f xs = total g xs := by rw [funext h]

end

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Law.sum (x : Law V K) (ys : List W) (f : W → V → K) :
    x.avg (fun i => total (fun y => f y i) ys) = total (fun y => x.avg (f y)) ys := by
  induction ys with
  | nil => simp only [total, Law.const]
  | cons a ys ih => simp only [total, Law.add, ih]

/-- A list of (root index, coefficient) pairs. Entries may be zero,
    repeated, or signed. The six-slot array is padded by the first slot,
    and an index referring to padding likewise refers to the first root.
    The seventh draw is inaccessible to the coefficient function. -/
structure Cut (K : Type) [Field K] [LE K] where
  order : List Adj
  coeff : Array3 Slot K → List (Slot × K)
  scale : K
  valid : 0 ≤ scale

namespace Cut

variable (q : Cut K)

def z (A : Array3 Slot K) := q.coeff (pull A (left .five))

def cost (A : Array3 Slot K) :=
  total (fun u => u.2 * total (fun v => v.2 *
    A (left .five u.1) (left .five v.1) g) (q.z A)) (q.z A)

def extra (A : Array3 Slot K) := (-q.scale) * q.cost (ordered q.order A)
def slope (A : Array3 Slot K) := q.scale * (Measure.mass (q.z (ordered q.order A)))^2

def lift (s : Slots V) (u : Slot × K) := (s (left .five u.1), u.2)

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem mass_lift (s : Slots V) (zs : List (Slot × K)) :
    Measure.mass (zs.map (lift s)) = Measure.mass zs := by
  unfold Measure.mass
  rw [total_map]
  rfl

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem cost_mean (G : Kernel V K) (x : Law V K) (i j k l m n : V) :
    let s := pack i j k l m n i
    x.avg (fun o => q.cost (pull G.A (pack i j k l m n o))) =
      G.pair x ((q.z (pull G.A s)).map (lift s)) := by
  let s := pack i j k l m n i
  let zs := q.z (pull G.A s)
  have e (o : V) : pack i j k l m n o ∘ left .five = s ∘ left .five := by
    funext z; cases z <;> rfl
  have he (o : V) : q.z (pull G.A (pack i j k l m n o)) = zs := by
    change q.coeff (pull G.A (pack i j k l m n o ∘ left .five)) =
      q.coeff (pull G.A (s ∘ left .five))
    rw [e]
  let costAt := fun (u v : Slot × K) o => G.A (lift s u).1 (lift s v).1 o
  have ek (o : V) (u v : Slot × K) :
      pull G.A (pack i j k l m n o) (left .five u.1) (left .five v.1) g =
      costAt u v o := by
    change G.A ((pack i j k l m n o ∘ left .five) u.1)
      ((pack i j k l m n o ∘ left .five) v.1) o = _
    rw [e]
    rfl
  simp only [cost, he, ek, Kernel.pair, total_map]
  rw [Law.sum x zs (fun u o => u.2 * total (fun v => v.2 * costAt u v o) zs)]
  apply total_congr
  intro u
  rw [Law.smul, Law.sum x zs (fun v o => v.2 * costAt u v o)]
  simp only [Law.smul]
  rfl

theorem averaged (G : Kernel V K) (x : Law V K) (hx : x.full) (hm : G.Maximum x) :
    0 ≤ seven x (fun s => q.extra (pull G.A s) + G.p x * q.slope (pull G.A s)) := by
  let F := fun A => (-q.scale) * q.cost A + G.p x * (q.scale * (Measure.mass (q.z A))^2)
  change 0 ≤ seven x (fun s => F (ordered q.order (pull G.A s)))
  rw [reorder]
  unfold seven
  iterate 6 (apply Law.nonneg; intro)
  rename_i i j k l m n
  let s := pack i j k l m n i
  let zs := q.z (pull G.A s)
  have he (o : V) : q.z (pull G.A (pack i j k l m n o)) = zs := by
    have e : pack i j k l m n o ∘ left .five = s ∘ left .five := by
      funext z; cases z <;> rfl
    change q.coeff (pull G.A (pack i j k l m n o ∘ left .five)) =
      q.coeff (pull G.A (s ∘ left .five))
    rw [e]
  have h := G.hessian_max x hx hm (zs.map (lift s))
  rw [mass_lift] at h
  have hp := OrderedRing.mul_le_mul_of_nonneg_left h q.valid
  unfold F
  rw [Law.add, Law.smul, cost_mean]
  simp only [he, Law.const]
  change 0 ≤ -q.scale * G.pair x (zs.map (lift s)) + G.p x * (q.scale * (Measure.mass zs)^2)
  grind

def extras (qs : List (Cut K)) (A : Array3 Slot K) := total (fun t => t.extra A) qs
def slopes (qs : List (Cut K)) (A : Array3 Slot K) := total (fun t => t.slope A) qs

theorem combined (G : Kernel V K) (x : Law V K) (hx : x.full) (hm : G.Maximum x)
    (qs : List (Cut K)) :
    0 ≤ seven x (fun s => extras qs (pull G.A s) + G.p x * slopes qs (pull G.A s)) := by
  let F := fun t s => Cut.extra t (pull G.A s) + G.p x * Cut.slope t (pull G.A s)
  have eq (s : Slots V) : extras qs (pull G.A s) + G.p x * slopes qs (pull G.A s) =
      total (fun t => F t s) qs := by
    unfold F
    rw [total_add, total_mul]
    rfl
  simp only [eq]
  rw [seven.sum x qs F]
  exact total_nonneg (fun t => averaged t G x hx hm) _

end Cut

/-- A complete conditional reduction including signed degree tests and
    six-root, graph-dependent second variation tests. -/
theorem Table.bound_cuts (C : Table K) (qs : List (Cut K)) {B : K}
    (check : C.ValidSlope B (Cut.extras qs) (Cut.slopes qs))
    (G : Kernel V K) (good : Good G)
    (x : Law V K) (hx : x.full) (hm : G.Maximum x) :
    G.p x ≤ B :=
  C.bound_slope check G good x (G.transfers x hx hm) (Cut.combined G x hx hm qs)

end Tetrahedron
#print axioms Tetrahedron.Table.bound_cuts
