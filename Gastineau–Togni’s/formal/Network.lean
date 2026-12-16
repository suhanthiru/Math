import Network.Orient
import Network.Tests

/-!
Packing edge-coloring of connected finite simple subcubic graphs.
The public model is in Network/Subcubic.lean and Network/Line.lean.
None denotes the fourth color. In particular its separation is imposed
in the line graph of the input, before any deletion.
-/
namespace Network.Subcubic
variable {V E : Type} {G : Subcubic V E}

/-- Preserve the reserved colors of any unrestricted minimum coloring. -/
theorem prescribed_packing (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional) {r : V → List Hue} (s : G.Reserves r)
    {f : Paint E} (p : G.Proper f) (minimum : G.Optimal M f) (av : G.Avoids r f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧ G.Avoids r g :=
  prescribed_from_table Packing.Local.tested N M conn ok s p minimum av

/-- Fix all colors on S whenever the given proper coloring is minimum even
after the incidences of S are ignored. All edges meeting S are ordinary. -/
theorem fixed_edges (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional) {S : E → Prop}
    {f : Paint E} (p : G.Proper f) (opt : G.OffOptimal S M f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧
      (∀ e, S e → g e = f e) ∧ G.Protected S g :=
  fixed_from_table Packing.Local.tested N M conn ok p opt

/-- Protect all bridges simultaneously and keep their given colors.
The presence of a bridge alone suffices to avoid the two exceptions. -/
theorem bridge_packing (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (has : ∃ e, G.Bridge e)
    {f : Paint E} (p : G.Proper f) (opt : G.Optimal M f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧
      (∀ e, G.Bridge e → g e = f e) ∧ G.Protected G.Bridge g :=
  fixed_or_nonempty Packing.Local.tested N M conn (fun no => False.elim (no has)) p
    (Bridge.optimal (fun _ h => h) opt)

/-- Protect a specified deficient vertex and every neighbor. -/
theorem root_packing (N : Catalog V) (M : Catalog E) (conn : G.Connected)
    (x : V) (small : (G.row x).length ≤ 2) :
    ∃ f, G.LinePacking f ∧ G.FullEnds f ∧ G.Optimal M f ∧ G.Avoid x f :=
  root_from_table Packing.Local.tested N M conn small

/-- After cutting bridges, name at most one vertex of resulting degree
at most two per component. Their closed neighborhoods can all be avoided. -/
theorem assigned_packing (N : Catalog V) (M : Catalog E) (conn : G.Connected)
    {S : E → Prop} {U : V → Prop} (cut : ∀ d, S d → G.Bridge d) (any : ∃ d, S d)
    (sel : G.Assigned S U) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧ G.Protected S g ∧
      ∀ x, U x → G.Avoid x g :=
  assigned_from_table Packing.Local.tested N M conn cut any sel

/-- One bridge gets the extra step at both ends. Every other bridge gets
it at one end simultaneously. -/
theorem specified_bridge (N : Catalog V) (M : Catalog E) (conn : G.Connected)
    {d : E} (bridge : G.Bridge d) :
    ∃ f, G.LinePacking f ∧ G.FullEnds f ∧ G.Optimal M f ∧ G.Protected G.Bridge f ∧
      (∀ x, d ∈ G.row x → G.Avoid x f) ∧
      (∀ e, G.Bridge e → ∃ x, e ∈ G.row x ∧ G.Avoid x f) :=
  specified_from_table Packing.Local.tested N M conn bridge

/-- The fourth class has minimum size even among all sets whose deletion
leaves a properly three-edge-colorable graph. Each of its endpoints has
degree three in the input. -/
theorem minimum_packing (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional) :
    ∃ f, G.LinePacking f ∧ G.FullEnds f ∧ G.Optimal M f :=
  from_table Packing.Local.tested N M conn ok

/-- The two obstructions are exact, also for maximum degree at most three. -/
theorem characterization (N : Catalog V) (M : Catalog E) (conn : G.Connected) :
    (∃ f, G.LinePacking f) ↔ ¬G.Exceptional := by
  refine ⟨fun p ex => exceptions N M conn ex p,?_⟩
  intro h
  obtain ⟨f,p,_⟩ := minimum_packing N M conn h
  exact ⟨f,p⟩

/-- The conjecture for connected simple cubic graphs. -/
theorem gastineau_togni (N : Catalog V) (M : Catalog E) (conn : G.Connected)
    (_cubic : G.Cubic) (notP : ¬G.Petersen) (notT : ¬G.Tietze) :
    ∃ f, G.LinePacking f :=
  (characterization N M conn).mpr (fun h => h.elim notP notT)

/-- Prescribe all missing ordinary colors and at the same time avoid
the closed neighborhood of one vertex of degree at most two. -/
theorem root_with_colors (N : Catalog V) (M : Catalog E) (conn : G.Connected)
    (x : V) (small : (G.row x).length ≤ 2)
    {r : V → List Hue} (s : G.Reserves r) {f : Paint E}
    (p : G.Proper f) (minimum : G.Optimal M f) (av : G.Avoids r f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧ G.Avoids r g ∧ G.Avoid x g :=
  root_colors_from_table Packing.Local.tested N M conn small s p minimum av

/-- Keep all colors on a nonempty set S whose deletion preserves
resistance. Protect its endpoints and the closed neighborhood of one
specified deficient vertex per component of the deletion. -/
theorem fixed_with_roots (N : Catalog V) (M : Catalog E) (conn : G.Connected)
    {S : E → Prop} {U : V → Prop} (any : ∃ d, S d) (sel : G.Assigned S U)
    {f : Paint E} (p : G.Proper f) (opt : G.OffOptimal S M f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧
      (∀ e, S e → g e = f e) ∧ G.Protected S g ∧ ∀ x, U x → G.Avoid x g :=
  fixed_with_roots_from_table Packing.Local.tested N M conn any sel p opt

/-- All the extra clearance of specified_bridge while keeping the
ordinary colors of the given minimum coloring on every bridge. -/
theorem specified_with_colors (N : Catalog V) (M : Catalog E) (conn : G.Connected)
    {d : E} (bridge : G.Bridge d) {u : Paint E} (pu : G.Proper u) (opt : G.Optimal M u) :
    ∃ f, G.LinePacking f ∧ G.FullEnds f ∧ G.Optimal M f ∧
      (∀ e, G.Bridge e → f e = u e) ∧ G.Protected G.Bridge f ∧
      (∀ x, d ∈ G.row x → G.Avoid x f) ∧
      (∀ e, G.Bridge e → ∃ x, e ∈ G.row x ∧ G.Avoid x f) :=
  specified_colors_from_table Packing.Local.tested N M conn bridge pu opt

#print axioms root_with_colors
#print axioms fixed_with_roots
#print axioms specified_with_colors
#print axioms prescribed_packing
#print axioms fixed_edges
#print axioms bridge_packing
#print axioms root_packing
#print axioms assigned_packing
#print axioms specified_bridge
#print axioms minimum_packing
#print axioms characterization
#print axioms gastineau_togni
end Network.Subcubic
