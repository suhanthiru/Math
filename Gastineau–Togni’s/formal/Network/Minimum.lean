import Network.Basic

/-!
Index the defects by a type C. Exactness says a complete list of defects
indexed by C has no redundant or spurious entry. This lets the local
proofs use the same labels through rotations.
-/
namespace Network.Net

open Hue
variable {V E C : Type} (G : Net V E)

def Covers (f : Paint E) (t : C → E) := ∀ e, f e = none → ∃ i, t i = e

def Exact (C : Type) := ∀ (f : Paint E) (t : C → E), G.Proper f → Covers f t →
  (∀ i, f (t i) = none) ∧ Function.Injective t

structure State (C : Type) where
  f : Paint E
  hole : C → E
  opt : G.Exact C
  proper : G.Proper f
  covers : Covers f hole

noncomputable def put (f : Paint E) (e : E) (c : Option Hue) : Paint E :=
  fun d => by classical exact if d = e then c else f d

@[simp] theorem put_at (f : Paint E) (e : E) (c : Option Hue) : put f e c e = c := by
  simp [put]

theorem put_off {e d : E} (ne : d ≠ e) (f : Paint E) (c : Option Hue) : put f e c d = f d := by
  simp [put,ne]

variable {G} {f : Paint E} {x y z : V} {a b c : Hue} {e d : E}

theorem Proper.put_some (p : G.Proper f) (safe : ∀ x, G.I x e →
    ∀ d, G.I x d → d ≠ e → f d ≠ some a) :
    G.Proper (put f e (some a)) := by
  intro v g h t ig ih cg ch
  by_cases ge : g = e
  · subst g
    by_cases he : h = e
    · exact he.symm
    · rw [put_at] at cg
      rw [put_off he] at ch
      exact False.elim (safe _ ig _ ih he (ch.trans cg.symm))
  · rw [put_off ge] at cg
    by_cases he : h = e
    · subst h
      rw [put_at] at ch
      exact False.elim (safe _ ih _ ig ge (cg.trans ch.symm))
    · rw [put_off he] at ch
      exact p ig ih cg ch

theorem Proper.put_none (p : G.Proper f) (e : E) : G.Proper (put f e none) := by
  intro v g h t ig ih cg ch
  by_cases ge : g = e
  · simp [ge] at cg
  by_cases he : h = e
  · simp [he] at ch
  rw [put_off ge] at cg
  rw [put_off he] at ch
  exact p ig ih cg ch

theorem missing_at_hole (i : G.I x e) (h : f e = none) :
    ∃ a, G.Missing f x a := by
  apply Classical.byContradiction
  intro hn
  have uses : ∀ a, G.Uses f x a := fun a => not_missing.mp (fun m => hn ⟨a,m⟩)
  obtain ⟨d,id,cd⟩ := uses X
  obtain ⟨u,iu,cu⟩ := uses Y
  obtain ⟨v,iv,cv⟩ := uses Z
  obtain ⟨s,st⟩ := G.star i id (by grind)
  have hu := st.all _ iu
  have hv := st.all _ iv
  grind

namespace State
variable (S : G.State C)

@[simp] theorem uncolored (i : C) : S.f (S.hole i) = none :=
  (S.opt S.f S.hole S.proper S.covers).1 i

theorem injective : Function.Injective S.hole :=
  (S.opt S.f S.hole S.proper S.covers).2

theorem no_drop {g : Paint E} (p : G.Proper g)
    (sub : ∀ e, g e = none → S.f e = none) {e : E}
    (hole : S.f e = none) : g e = none := by
  obtain ⟨i,rfl⟩ := S.covers e hole
  exact (S.opt g S.hole p (fun d h => S.covers d (sub d h))).1 i

theorem no_fill (hole : S.f e = none) (a : Hue)
    (free : ∀ x, G.I x e → G.Missing S.f x a) : False := by
  have p := Proper.put_some S.proper (e := e) (a := a) (fun x i d j _ => free x i d j)
  have sub : ∀ d, put S.f e (some a) d = none → S.f d = none := by
    intro d h
    by_cases he : d = e
    · exact he.symm ▸ hole
    · rwa [put_off he] at h
  have h := S.no_drop p sub hole
  simp at h

theorem ends (hole : S.f e = none) : ∃ x y, G.Join x e y := by
  apply Classical.byContradiction
  intro hn
  apply S.no_fill hole X
  intro x i
  obtain ⟨y,j⟩ := G.other i
  exact False.elim (hn ⟨x,y,j⟩)

theorem other_uses (hole : S.f e = none) (j : G.Join x e y)
    (h : G.Missing S.f x a) : G.Uses S.f y a := by
  apply not_missing.mp
  intro miss
  apply S.no_fill hole a
  intro v i
  rcases j.all i with rfl | rfl <;> assumption

theorem not_leaf (hole : S.f e = none) (i : G.I x e) : ¬G.Leaf x := by
  intro leaf
  obtain ⟨y,j⟩ := G.other i
  obtain ⟨a,h⟩ := missing_at_hole j.right hole
  obtain ⟨d,id,hd⟩ := S.other_uses hole j.rev h
  rw [leaf _ _ id i,hole] at hd
  contradiction

end State
end Network.Net
