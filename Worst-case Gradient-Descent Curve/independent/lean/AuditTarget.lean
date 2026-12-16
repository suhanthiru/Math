import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
A stand-alone challenge statement. No part of the submitted Lean project is imported.

D is the effective domain. On its complement the encoded value is +∞, regardless
of the arbitrary value of f there. Closedness refers to the epigraph, not D.
The bound includes a chosen minimizer and the distance assumption of the PEP.
Only the upper bound is queried in dimension zero.
-/
noncomputable section
open scoped RealInnerProductSpace Gradient
namespace Referee

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Support (D : Set E) (f : E → ℝ) (x u : E) : Prop :=
  x ∈ D ∧ ∀ y ∈ D, f x + ⟪u, y - x⟫ ≤ f y

def Class (D : Set E) (f : E → ℝ) (μ L : ℝ) : Prop :=
  D.Nonempty ∧ IsClosed {z : E × ℝ | z.1 ∈ D ∧ f z.1 ≤ z.2} ∧
  ConvexOn ℝ D f ∧
  (∀ x y u v, Support D f x u → Support D f y v →
    (1/L) * ‖u - v‖ ≤ ‖x - y‖) ∧
  ConvexOn ℝ D (fun x => f x - μ/2 * ‖x‖^2)

def Start (D : Set E) (f : E → ℝ) (s x : E) (R : ℝ) : Prop :=
  s ∈ D ∧ (∀ y ∈ D, f s ≤ f y) ∧ ‖x-s‖ ≤ R

/-- The only extension conventions in the statement are the smooth limit
and the removable singularity at 1-κh=0. The printed exponent is an integer. -/
def answer (μ L h R : ℝ) (N : ℕ) : ℝ :=
  let κ := μ/L
  L * R * max
    (if κ = 0 then 1/(N*h + 1) else
     if 1-κ*h = 0 then 0 else κ/((κ-1) + (1-κ*h)^(-(N : ℤ))))
    (|1-h|^N)

/-- The universal claim uses actual analytic gradients. There is no oracle
or domain-membership assumption on any iterate, including the initial one. -/
def Conjecture3 : Prop :=
  ∀ (d N : ℕ) (_ : 0 < N) (μ L h R : ℝ), 0 ≤ μ → μ < L → 0 ≤ h → h ≤ 2 → 0 ≤ R →
  ∀ (D : Set (Space d)) (f : Space d → ℝ) (s : Space d) (X : ℕ → Space d),
    Class D f μ L → Start D f s (X 0) R →
    (∀ i < N, X (i+1) = X i - (h/L) • ∇ f (X i)) →
    ‖∇ f (X N)‖ ≤ answer μ L h R N

/-- Separate tightness challenge, even allowing the selection of arbitrary
subgradients in the finite run. -/
def Values (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ L h R : ℝ) (N : ℕ) : Set ℝ :=
  {v | ∃ (D : Set E) (f : E → ℝ) (s : E) (X G : ℕ → E),
    Class D f μ L ∧ Start D f s (X 0) R ∧
    (∀ i ≤ N, Support D f (X i) (G i)) ∧
    (∀ i < N, X (i+1) = X i - (h/L) • G i) ∧ ‖G N‖ = v}

def Sharp : Prop :=
  ∀ (d N : ℕ) (_ : 0 < d) (_ : 0 < N) (μ L h R : ℝ),
    0 ≤ μ → μ < L → 0 ≤ h → h ≤ 2 → 0 ≤ R →
    IsGreatest (Values (Space d) μ L h R N) (answer μ L h R N)

end Referee
