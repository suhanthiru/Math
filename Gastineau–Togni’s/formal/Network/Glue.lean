import Network.Project

/-! Substituting a local coloring. Count and distance arguments work
also for edge labels that are inactive in one of the graphs. -/
namespace Network.Net
variable {V E : Type} (G : Net V E) (R : V → Prop) (f g : Paint E)

def ProperAt (x : V) := ∀ ⦃e d a⦄, G.I x e → G.I x d →
    f e = some a → f d = some a → e = d

def OutsideProper := ∀ x, ¬ R x → G.ProperAt f x

/-- A patch keeps every color visible outside, including those on
edges crossing the cut. It need only be proper inside. -/
structure Patch (k : Nat) : Prop where
  agree : ∀ ⦃e⦄, ¬G.Interior R e → g e = f e
  proper : ∀ x, R x → G.ProperAt g x
  cost : ∃ l : List E, l.length ≤ k ∧ ∀ ⦃e⦄, G.Interior R e → g e = none → e ∈ l
  safe : ∀ ⦃e⦄, G.Interior R e → g e = none → G.SafeEdge e
  far : ∀ ⦃e d⦄, G.Interior R e → g e = none → G.Interior R d → g d = none →
    e ≠ d → G.Far e d

variable {G R f g} {k : Nat} {e d s : E} {x : V} {a b : Hue}

theorem outer (i : G.I x e) (t : ¬R x) : ¬G.Interior R e := fun h => t (h x i)

theorem Proper.atV (p : G.Proper f) (x : V) : G.ProperAt f x := @p x

theorem Star.proper (h : G.Star x e d s) (a : f e = some b)
    {c t : Hue} (u : f d = some c) (v : f s = some t) (tri : Hue.Tri b c t) :
    G.ProperAt f x := by
  intro l m z il im hl hm
  obtain ⟨bc,bt,ct⟩ := tri
  have := h.all l il
  have := h.all m im
  grind

namespace Patch
variable (P : G.Patch R f g k)
include P

theorem proper_all (out : G.OutsideProper R f) : G.Proper g := by
  intro x e d a i j he hd
  by_cases r : R x
  · exact P.proper _ r i j he hd
  rw [P.agree (outer i r)] at he
  rw [P.agree (outer j r)] at hd
  exact out _ r i j he hd

theorem bound (M : Catalog E) (lost : List E) (nd : lost.Nodup)
    (h : ∀ e ∈ lost, G.Interior R e ∧ f e = none) :
    M.cost g + lost.length ≤ M.cost f + k := by
  obtain ⟨l,len,sub⟩ := P.cost
  apply Nat.le_trans (M.budget lost l nd (fun e he => (h e he).2) _) (Nat.add_le_add_left len _)
  intro e he
  by_cases t : G.Interior R e
  · exact .inl (sub t he)
  · rw [P.agree t] at he
    exact .inr ⟨he,fun m => t (h e m).1⟩

theorem increase (M : Catalog E) : M.cost g ≤ M.cost f + k :=
  P.bound M [] (by simp) (by simp)

end Patch

namespace Fan
variable (F : G.Fan R)

theorem outside_proper (p : F.graph.Proper f) : G.OutsideProper R f := by
  intro x r e d a i j
  exact p ((F.outside r).mpr i) ((F.outside r).mpr j)

theorem induce (out : G.OutsideProper R f) (star : ∀ ⦃e d a⦄,
    F.arm e → F.arm d → f e = some a → f d = some a → e = d) : F.graph.Proper f := by
  intro x e d a i j he hd
  by_cases r : R x
  · by_cases eq : x = F.b
    · subst x; exact star (F.at_b.mp i) (F.at_b.mp j) he hd
    · exact F.tip_only r eq i j
  exact out x r ((F.outside r).mp i) ((F.outside r).mp j) he hd

theorem lift (p : F.graph.Packing f) (P : G.Patch R f g k)
    (sep : ∀ ⦃e d⦄, G.Interior R e → g e = none → ¬G.Interior R d → f d = none →
      G.Far e d) : G.Packing g := by
  have safe : ∀ e, g e = none → G.SafeEdge e := by
    intro e he
    by_cases t : G.Interior R e
    · exact P.safe t he
    rw [P.agree t] at he
    exact F.proj_safe t (fun x i => ⟨(p.2 e he x i).1,(p.2 e he x i).2.1⟩)
  refine ⟨P.proper_all (F.outside_proper p.1),?_⟩
  intro e he x ix
  refine ⟨(safe _ he x ix).1,(safe _ he x ix).2,?_⟩
  intro d hd ne
  by_cases t : G.Interior R e
  · by_cases u : G.Interior R d
    · exact P.far t he u hd ne x ix
    rw [P.agree u] at hd
    exact sep t he u hd x ix
  rw [P.agree t] at he
  by_cases u : G.Interior R d
  · exact (sep u hd t he).rev x ix
  rw [P.agree u] at hd
  exact F.proj_far t u (fun v i => (p.2 _ he v i).2.2 _ hd ne) x ix

/-- Preserve a pair of different arm colors, blank the remaining arm,
and give an ordinary color to unused interior labels. -/
theorem drop_arm (M : Catalog E) (lost : List E) (nd : lost.Nodup)
    (holes : ∀ e ∈ lost, G.Interior R e ∧ f e = none)
    (out : G.OutsideProper R g)
    (keep : ∀ e, ¬G.Interior R e → g e = none → f e = none)
    (arms : ∀ t, F.arm t → t = e ∨ t = d ∨ t = s)
    (ha : g e = some a) (hb : g d = some b) (ne : a ≠ b) :
    ∃ u, F.graph.Proper u ∧ M.cost u + lost.length ≤ M.cost f + 1 ∧
      ∀ t, ¬G.Interior R t → t ≠ s → u t = g t := by
  classical
  let v := fun t => if G.Interior R t ∧ ¬F.arm t then some Hue.X else g t
  let u := put v s none
  have off : ∀ t c, u t = some c → t ≠ s ∧
      (¬(G.Interior R t ∧ ¬F.arm t) → g t = some c) := by
    intro t c h
    have ns : t ≠ s := by intro he; simp [u,he] at h
    exact ⟨ns,fun no => by simpa [u,put_off ns,v,no] using h⟩
  refine ⟨u,F.induce ?_ ?_,M.budget lost [s] nd (fun e he => (holes _ he).2) ?_,?_⟩
  · intro x r l m c il im hl hm
    exact out x r il im ((off l c hl).2 (fun h => outer il r h.1))
      ((off m c hm).2 (fun h => outer im r h.1))
  · intro l m c il im hl hm
    have lh := (off _ _ hl).2 (fun h => h.2 il)
    have mh := (off _ _ hm).2 (fun h => h.2 im)
    have lne := (off _ _ hl).1
    have mne := (off _ _ hm).1
    have := arms _ il
    have := arms _ im
    grind
  · intro t h
    by_cases eq : t = s
    · exact .inl (by simp [eq])
    have ht : v t = none := by simpa [u,put_off eq] using h
    by_cases r : G.Interior R t
    · have ar : F.arm t := Classical.byContradiction (fun no => by simp [v,r,no] at ht)
      have clock : g t = none := by simpa [v,ar] using ht
      have := arms t ar
      grind
    · have clock : g t = none := by simpa [v,r] using ht
      exact .inr ⟨keep t r clock,fun mem => r (holes _ mem).1⟩
  · intro t outside ns
    simp [u,put_off ns,v,outside]

end Fan
end Network.Net
