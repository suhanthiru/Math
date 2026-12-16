/- Lean 4.8 core. Logical part of the neighbourhood certificates.
   This file does not trust a particular generator. The finite catalogue,
   the mapping of its records to boards, and the byte parser are separate. -/
namespace Gluing
variable {X V W : Type}

abbrev Colouring (V : Type) := V → V → Bool
def Edge (g : Colouring V) (c : Bool) (u v : V) := u ≠ v ∧ g u v = c

def Four (g : Colouring V) (c : Bool) (a b d e : V) :=
  Edge g c a b ∧ Edge g c a d ∧ Edge g c a e ∧
  Edge g c b d ∧ Edge g c b e ∧ Edge g c d e

def Five (g : Colouring V) (c : Bool) (z a b d e : V) :=
  Edge g c z a ∧ Edge g c z b ∧ Edge g c z d ∧ Edge g c z e ∧
  Four g c a b d e

def Clean (g : Colouring V) := ∀ c z a b d e, ¬ Five g c z a b d e

def Embeds (h : Colouring W) (g : Colouring V) (i : W → V) :=
  ∀ c a b, Edge h c a b → Edge g c (i a) (i b)

theorem four_map {g : Colouring V} {h : Colouring W} {i : W → V}
    (inc : Embeds h g i) {c a b d e} (q : Four h c a b d e) :
    Four g c (i a) (i b) (i d) (i e) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := q
  exact ⟨inc _ _ _ h₁,inc _ _ _ h₂,inc _ _ _ h₃,inc _ _ _ h₄,inc _ _ _ h₅,inc _ _ _ h₆⟩

theorem restrict {g : Colouring V} {h : Colouring W} {i : W → V}
    (inc : Embeds h g i) (ok : Clean g) : Clean h := by
  rintro c z a b d e ⟨h₁,h₂,h₃,h₄,t⟩
  exact ok c (i z) (i a) (i b) (i d) (i e)
    ⟨inc _ _ _ h₁,inc _ _ _ h₂,inc _ _ _ h₃,inc _ _ _ h₄,four_map inc t⟩

def GoodBoard (h : Colouring W) :=
  (∀ a b d e, ¬ Four h true a b d e) ∧
  (∀ z a b d e, ¬ Five h false z a b d e)

theorem neighbour {g : Colouring V} {h : Colouring W} {i : W → V}
    (inc : Embeds h g i) (z : V) (red : ∀ u, Edge g true z (i u)) (ok : Clean g) :
    GoodBoard h := by
  refine ⟨?_,restrict inc ok false⟩
  intro a b d e k
  exact ok true z (i a) (i b) (i d) (i e)
    ⟨red a,red b,red d,red e,four_map inc k⟩

/-- The 43-vertex statement can be pulled back whenever the retained
    vertices exclude all common neighbours of the specified pair.
    Choosing such a set is the elementary size argument in the note. -/
theorem deletion {g : Colouring V} {h : Colouring W} {i : W → V}
    (inc : Embeds h g i) (u v : W) (uv : Edge h true u v)
    (deleted : ∀ w, Edge g true (i u) (i w) → ¬ Edge g true (i v) (i w))
    (base : Clean h → Edge h true u v → ∃ w, Edge h true u w ∧ Edge h true v w) :
    ¬ Clean g := by
  intro ok
  obtain ⟨w,uw,vw⟩ := base (restrict inc ok) uv
  exact deleted w (inc _ _ _ uw) (inc _ _ _ vw)

/- Each active row forbids setting all its variables to its own colour. -/
abbrev Region (X : Type) := (X → Bool) → Prop
structure Row (X : Type) where
  colour : Bool
  uses : X → Prop

def Satisfies (rows : Row X → Prop) (x : X → Bool) :=
  ∀ r, rows r → ∃ v, r.uses v ∧ x v ≠ r.colour
def WithBit (p : Region X) (v : X) (b : Bool) : Region X := fun x => p x ∧ x v = b

/-- Interpreted tree including the unit steps regenerated at a leaf. -/
inductive Reject (rows : Row X → Prop) : Region X → Prop where
  | conflict {p : Region X} (r : Row X) (active : rows r)
      (full : ∀ x, p x → ∀ v, r.uses v → x v = r.colour) : Reject rows p
  | unit {p : Region X} (r : Row X) (active : rows r) (u : X)
      (rest : ∀ x, p x → ∀ v, r.uses v → v ≠ u → x v = r.colour)
      (next : Reject rows (WithBit p u (!r.colour))) : Reject rows p
  | split {p : Region X} (u : X)
      (blue : Reject rows (WithBit p u false))
      (red : Reject rows (WithBit p u true)) : Reject rows p

theorem reject_sound {rows : Row X → Prop} {p : Region X} (proof : Reject rows p)
    (x : X → Bool) (sat : Satisfies rows x) : ¬ p x := by
  induction proof with
  | conflict r hr full =>
    intro hx
    obtain ⟨v,hv,b⟩ := sat r hr
    exact b (full x hx v hv)
  | unit r hr u rest _ ih =>
    intro hx
    obtain ⟨v,hv,b⟩ := sat r hr
    have h : v = u := by
      apply Classical.byContradiction
      intro ne
      exact b (rest x hx v hv ne)
    subst v
    apply ih
    refine ⟨hx,?_⟩
    cases t : r.colour <;> cases e : x u <;> simp_all
  | split u _ _ ih₀ ih₁ =>
    intro hx
    cases t : x u with
    | false => exact ih₀ ⟨hx,t⟩
    | true => exact ih₁ ⟨hx,t⟩

/-- A single checked local subproblem suffices. Missing host constraints
    cause no logical issue. Each row used must forbid an actual clique. -/
theorem exclude {g : Colouring V} {h : Colouring W} {i : W → V}
    (inc : Embeds h g i) (z : V) (red : ∀ u, Edge g true z (i u))
    (rows : Row X → Prop) (x : X → Bool)
    (events : GoodBoard h → Satisfies rows x)
    (proof : Reject rows (fun _ => True)) : ¬ Clean g := by
  intro ok
  exact reject_sound proof x (events (neighbour inc z red ok)) trivial

#print axioms neighbour
#print axioms deletion
#print axioms reject_sound
#print axioms exclude
end Gluing
