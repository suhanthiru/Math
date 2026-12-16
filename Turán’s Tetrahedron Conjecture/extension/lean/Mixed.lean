import Cuts

/-!
A conditional displacement may itself be an average of signed measures.
The two copies in the sampled bilinear form are independent. The root
vertices and the root type remain fixed throughout the conditional statement.
-/

namespace Tetrahedron
open Lean.Grind Std Measure
variable {K V U : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
  [LawfulOrderLT K] [OrderedRing K]

namespace Mixed

def meanAtoms (u : Law U K) (f : U → List (V × K)) : List (V × K) :=
  u.support.flatMap fun a => (f a).map fun q => (q.1, u.weight a * q.2)

section
omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

omit [LE K] [LT K] in
theorem total_append (f : V → K) (s t : List V) :
    total f (s ++ t) = total f s + total f t := by
  induction s with
  | nil => simp only [List.nil_append, total]; grind
  | cons a s ih => simp only [List.cons_append, total, ih]; grind

theorem mean_run (u : Law U K) (f : U → List (V × K)) (g : V → K) :
    (atoms (meanAtoms u f)).run g =
      u.avg fun a => (atoms (f a)).run g := by
  unfold atoms meanAtoms Law.avg
  dsimp only
  induction u.support with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, total_append, total_map, total, ih]
    have eq : (fun q : V × K => u.weight a * q.2 * g q.1) =
        (fun q => u.weight a * (q.2 * g q.1)) := by funext; grind
    rw [eq, total_mul]

omit [LE K] [LT K] in
theorem run_one (z : List (V × K)) :
    (atoms z).run (fun _ => 1) = mass z := by
  unfold atoms mass
  dsimp only
  have h : (fun a : V × K => a.2 * 1) = Prod.snd := by funext; grind
  rw [h]

theorem mean_mass (u : Law U K) (f : U → List (V × K)) :
    mass (meanAtoms u f) = u.avg (fun a => mass (f a)) := by
  rw [← run_one, mean_run]
  simp only [run_one]

theorem atoms_fubini (u : Law U K) (z : List (V × K)) (g : V → U → K) :
    (atoms z).run (fun i => u.avg (g i)) =
      u.avg (fun a => (atoms z).run (fun i => g i a)) := by
  induction z with
  | nil => simp only [atoms, total, Law.const]
  | cons a z ih =>
    simp only [atoms, total, Law.add, Law.smul] at ih ⊢
    rw [ih]

theorem mean_pair (G : Kernel V K) (x : Law V K) (u : Law U K)
    (f : U → List (V × K)) :
    G.pair x (meanAtoms u f) =
      u.avg (fun a => u.avg (fun b =>
        G.form (atoms (f a)) (atoms (f b)) x.measure)) := by
  change G.form (atoms (meanAtoms u f)) (atoms (meanAtoms u f)) x.measure = _
  unfold Kernel.form
  rw [mean_run]
  apply congrArg u.avg
  funext a
  simp only [mean_run]
  exact atoms_fubini u (f a) (fun i b =>
    (atoms (f b)).run (fun j => x.measure.run (G.A i j)))

end

/-- Applies for any finite law on the extension block, in particular
    one draw for four roots or two private draws for two roots. -/
theorem bound (G : Kernel V K) (x : Law V K) (hx : x.full)
    (hm : G.Maximum x) (u : Law U K) (f : U → List (V × K)) :
    u.avg (fun a => u.avg (fun b =>
      G.form (atoms (f a)) (atoms (f b)) x.measure)) ≤
    G.p x * u.avg (fun a => u.avg (fun b => mass (f a) * mass (f b))) := by
  have h := G.hessian_max x hx hm (meanAtoms u f)
  rw [mean_pair, mean_mass] at h
  simp only [Law.smul, Law.rsmul]
  have e : u.avg (fun a => mass (f a)) * u.avg (fun a => mass (f a)) =
      (u.avg (fun a => mass (f a))) ^ 2 := by grind
  rw [e]
  exact h

end Mixed
end Tetrahedron
#print axioms Tetrahedron.Mixed.bound
