import Init

/-!
Incidence model for the padded graphs of the proof. Each live edge has
exactly two ends, the graph is simple, and vertices have degree 0, 1
or 3. Unused labels may be retained under contractions. No enumeration
or finiteness is needed for the local arguments.
-/
namespace Network

inductive Hue where
  | X | Y | Z
  deriving DecidableEq, Repr

namespace Hue

def rank : Hue → Nat | X => 2 | Y => 1 | Z => 0
theorem bound (a : Hue) : a.rank ≤ 2 := by cases a <;> decide
theorem inj : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> simp_all [rank]

def third : Hue → Hue → Hue
  | X, Y | Y, X => Z
  | X, Z | Z, X => Y
  | Y, Z | Z, Y => X
  | a, _ => a

def Tri (a b c : Hue) := a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem complete {a b : Hue} (h : a ≠ b) : Tri a b (third a b) := by
  cases a <;> cases b <;> simp_all [third,Tri]

theorem Tri.rotate {a b c : Hue} (h : Tri a b c) : Tri b c a :=
  ⟨h.2.2,h.1.symm,h.2.1.symm⟩

theorem Tri.flip {a b c : Hue} (h : Tri a b c) : Tri a c b :=
  ⟨h.2.1,h.1,h.2.2.symm⟩

theorem Tri.all {a b c : Hue} (h : Tri a b c) (t : Hue) :
    t = a ∨ t = b ∨ t = c := by
  cases a <;> cases b <;> cases c <;> cases t <;> simp_all [Tri]

theorem third_unique {a b c : Hue} (h : Tri a b c) : third a b = c := by
  have h' := complete h.1
  exact ((h.all _).resolve_left h'.2.1.symm).resolve_left h'.2.2.symm

def swap (a b t : Hue) : Hue := if t = a then b else if t = b then a else t

@[simp] theorem swap_left (a b : Hue) : swap a b a = b := by simp [swap]
@[simp] theorem swap_right (a b : Hue) : swap a b b = a := by simp [swap]

theorem swap_fixed {a b t : Hue} (h : t ≠ a) (k : t ≠ b) : swap a b t = t := by
  simp [swap,h,k]

@[simp] theorem swap_twice (a b t : Hue) : swap a b (swap a b t) = t := by
  by_cases h : t = a
  · subst t; simp
  by_cases k : t = b
  · subst t; simp
  simp [swap_fixed h k]

theorem swap_inj (a b : Hue) : Function.Injective (swap a b) := by
  intro x y hh
  simpa using congrArg (swap a b) hh

end Hue

abbrev Paint (E : Type) := E → Option Hue

structure Net (V E : Type) where
  I : V → E → Prop
  ends : ∀ {x e}, I x e → ∃ y, x ≠ y ∧ I y e ∧ ∀ z, I z e → z = x ∨ z = y
  simple : ∀ {x y e d}, x ≠ y → I x e → I y e → I x d → I y d → e = d
  cubic : ∀ {x e d}, I x e → I x d → e ≠ d →
    ∃ s, I x s ∧ e ≠ s ∧ d ≠ s ∧ ∀ t, I x t → t = e ∨ t = d ∨ t = s

namespace Net
variable {V E : Type} (G : Net V E)

structure Join (x : V) (e : E) (y : V) : Prop where
  left : G.I x e
  right : G.I y e
  ne : x ≠ y

/-- A vertex with two distinct incidences has exactly three. -/
structure Star (x : V) (e d s : E) : Prop where
  l : G.I x e
  m : G.I x d
  r : G.I x s
  lm : e ≠ d
  lr : e ≠ s
  mr : d ≠ s
  all : ∀ t, G.I x t → t = e ∨ t = d ∨ t = s

def Leaf (x : V) := ∀ e d, G.I x e → G.I x d → e = d

def Adj (x y : V) := ∃ e, G.Join x e y
def Close (x y : V) := x = y ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y
def Marked (x : V) := ∃ y, G.Adj x y ∧ G.Leaf y

def Proper (f : Paint E) := ∀ ⦃x e d a⦄, G.I x e → G.I x d →
  f e = some a → f d = some a → e = d

def Missing (f : Paint E) (x : V) (a : Hue) := ∀ e, G.I x e → f e ≠ some a
def Uses (f : Paint E) (x : V) (a : Hue) := ∃ e, G.I x e ∧ f e = some a

def Packing (f : Paint E) := G.Proper f ∧
  ∀ e, f e = none → ∀ x, G.I x e → ¬ G.Leaf x ∧ ¬ G.Marked x ∧
    ∀ d, f d = none → e ≠ d → ∀ y, G.I y d → ¬ G.Close x y

theorem other {x : V} {e : E} (h : G.I x e) : ∃ y, G.Join x e y := by
  obtain ⟨y,ne,hy,_⟩ := G.ends h
  exact ⟨y,h,hy,ne⟩

theorem star {x : V} {e d : E} (he : G.I x e) (hd : G.I x d) (ne : e ≠ d) :
    ∃ s, G.Star x e d s := by
  obtain ⟨s,hs,es,ds,all⟩ := G.cubic he hd ne
  exact ⟨s,he,hd,hs,ne,es,ds,all⟩

variable {G} {x y z : V} {e d s : E} {f : Paint E} {a b : Hue}

theorem Join.rev (j : G.Join x e y) : G.Join y e x := ⟨j.right,j.left,j.ne.symm⟩
theorem Join.all (j : G.Join x e y) (hz : G.I z e) : z = x ∨ z = y := by
  obtain ⟨w,_,_,all⟩ := G.ends j.left
  have yw := (all _ j.right).resolve_left j.ne.symm
  rw [yw]
  exact all _ hz

theorem Join.unique (j : G.Join x e y) (k : G.Join x e z) : z = y :=
  (j.all k.right).resolve_left k.ne.symm

theorem Join.same (j : G.Join x e y) (k : G.Join x d y) : e = d :=
  G.simple j.ne j.left j.right k.left k.right

theorem Star.flip (h : G.Star x e d s) : G.Star x e s d :=
  ⟨h.l,h.r,h.m,h.lr,h.lm,h.mr.symm,fun t i => by have hh := h.all t i; grind⟩
theorem Star.rotate (h : G.Star x e d s) : G.Star x d s e :=
  ⟨h.m,h.r,h.l,h.mr,h.lm.symm,h.lr.symm,fun t i => by have hh := h.all t i; grind⟩

theorem Star.not_leaf (h : G.Star x e d s) : ¬ G.Leaf x :=
  fun hl => h.lm (hl _ _ h.l h.m)

theorem Proper.diff (h : G.Proper f) (i : G.I x e) (j : G.I x d)
    (ne : e ≠ d) (he : f e = some a) (hd : f d = some b) : a ≠ b :=
  fun eq => ne (h i j he (eq.symm ▸ hd))

theorem not_missing : ¬ G.Missing f x a ↔ G.Uses f x a := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => h (fun e i he => hn ⟨e,i,he⟩)
  · rintro ⟨e,i,he⟩ miss
    exact miss _ i he

theorem Star.missing (h : G.Star x e d s) (he : f e ≠ some a)
    (hd : f d ≠ some a) (hs : f s ≠ some a) : G.Missing f x a := by
  intro t ht
  rcases h.all t ht with rfl | rfl | rfl <;> assumption

end Net
end Network
