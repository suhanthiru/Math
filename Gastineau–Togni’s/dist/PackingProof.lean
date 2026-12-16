import Std

/-!
# A minimum fourth color class in subcubic graphs

Standalone version of the proof of Gastineau and Togni's Conjecture 1.
Run with Lean 4.24.0 using `lean PackingProof.lean`. No other libraries,
input data or generated files are required. The numbered comments show
the original file boundaries. The public theorems are at the end, in
Network.Subcubic. Search for the following declarations.

* Network/Subcubic.lean defines the input graph, the named exceptions,
  proper partial colorings, full endpoints and the minimum cost.
* Network/Line.lean states the walk condition in the original line graph.
* Network.lean gives the general theorems minimum_packing and
  characterization, the requested cubic theorem gastineau_togni
  and the refinements for prescribed colors, roots and bridges.

Generated from the modular project by src/single_file.py.
-/

/- 1. Network/Basic.lean -/
section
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
end

/- 2. Network/Minimum.lean -/
section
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
end

/- 3. Network/Path.lean -/
section
/-!
Simple paths in two-color components. A path is recorded by a function
on a finite initial interval. Extending to a vertex already visited just
truncates the path at that vertex.
-/
namespace Network

variable {V : Type}

structure Chain (A : V → V → Prop) (x y : V) where
  n : Nat
  p : Nat → V
  start : p 0 = x
  finish : p n = y
  step : ∀ i, i < n → A (p i) (p (i+1))
  inject : ∀ i j, i ≤ n → j ≤ n → p i = p j → i = j

namespace Chain
variable {A : V → V → Prop} {x y z : V}

def trivial (A : V → V → Prop) (x : V) : Chain A x x :=
  ⟨0,fun _ => x,rfl,rfl,fun _ h => False.elim (Nat.not_lt_zero _ h),
    fun _ _ _ _ _ => by omega⟩

def On (L : Chain A x y) (v : V) := ∃ i, i ≤ L.n ∧ L.p i = v

theorem left (L : Chain A x y) : L.On x := ⟨0,Nat.zero_le _,L.start⟩
theorem right (L : Chain A x y) : L.On y := ⟨L.n,Nat.le_refl _,L.finish⟩
theorem pos (L : Chain A x y) (ne : x ≠ y) : 0 < L.n := by
  have nn : L.n ≠ 0 := fun h => ne <| L.start.symm.trans
    ((congrArg L.p h.symm).trans L.finish)
  omega

theorem extend (L : Chain A x y) (s : A y z) : Nonempty (Chain A x z) := by
  by_cases h : L.On z
  · obtain ⟨k,hk,eq⟩ := h
    exact ⟨k,L.p,L.start,eq,fun i hi => L.step i (by omega),
      fun i j hi hj => L.inject i j (by omega) (by omega)⟩
  let q := fun i => if i ≤ L.n then L.p i else z
  have before : ∀ i, i ≤ L.n → q i = L.p i := fun _ hi => if_pos hi
  have last : q (L.n+1) = z := if_neg (by omega)
  refine ⟨L.n+1,q,(before 0 (Nat.zero_le _)).trans L.start,last,?_,?_⟩
  · intro i hi
    rw [before i (by omega)]
    by_cases he : i = L.n
    · rw [he,last,L.finish]
      exact s
    · rw [before _ (by omega)]
      exact L.step _ (by omega)
  · intro i j hi hj eq
    by_cases ki : i ≤ L.n
    · rw [before i ki] at eq
      by_cases kj : j ≤ L.n
      · rw [before j kj] at eq
        exact L.inject _ _ ki kj eq
      · rw [show j = L.n+1 by omega,last] at eq
        exact False.elim (h ⟨i,ki,eq⟩)
    · rw [show i = L.n+1 by omega,last] at eq
      by_cases kj : j ≤ L.n
      · rw [before j kj] at eq
        exact False.elim (h ⟨j,kj,eq.symm⟩)
      · omega

theorem induction (L : Chain A x y) {P : V → Prop} (start : P x)
    (step : ∀ u v, P u → A u v → P v) : P y := by
  have aux : ∀ i, i ≤ L.n → P (L.p i) := by
    intro i
    induction i with
    | zero => intro; rw [L.start]; exact start
    | succ i ih => exact fun h => step _ _ (ih (by omega)) (L.step _ h)
  rw [← L.finish]
  exact aux _ (Nat.le_refl _)

end Chain

namespace Net
variable {E : Type} (G : Net V E) (f : Paint E) (a b : Hue)

def Step (x y : V) := ∃ e, G.Join x e y ∧ (f e = some a ∨ f e = some b)
def Tip (x : V) := G.Missing f x a ∨ G.Missing f x b
def Reach (x y : V) := Nonempty (Chain (G.Step f a b) x y)

variable {G f a b} {x y z v : V}

theorem Step.rev (h : G.Step f a b x y) : G.Step f a b y x := by
  obtain ⟨e,j,h⟩ := h
  exact ⟨e,j.rev,h⟩

theorem Reach.self (G : Net V E) (f : Paint E) (a b : Hue) (x : V) :
    G.Reach f a b x x := ⟨Chain.trivial _ _⟩

theorem Reach.more (h : G.Reach f a b x y) (s : G.Step f a b y z) :
    G.Reach f a b x z := by
  obtain ⟨L⟩ := h
  exact L.extend s

theorem Tip.unique (h : G.Tip f a b x) (pf : G.Proper f)
    (s : G.Step f a b x y) (t : G.Step f a b x z) : y = z := by
  obtain ⟨d,j,hj⟩ := s
  obtain ⟨e,k,hk⟩ := t
  have de : d = e := by
    rcases h with h | h
    · exact pf j.left k.left (hj.resolve_left (h d j.left)) (hk.resolve_left (h e k.left))
    · exact pf j.left k.left (hj.resolve_right (h d j.left)) (hk.resolve_right (h e k.left))
  subst e
  exact k.unique j

theorem Step.only_two (pf : G.Proper f) (s : G.Step f a b x y) (t : G.Step f a b x z)
    (u : G.Step f a b x v) (ne : y ≠ z) : v = y ∨ v = z := by
  obtain ⟨d,j,hj⟩ := s
  obtain ⟨e,k,hk⟩ := t
  obtain ⟨w,l,hl⟩ := u
  have de : d ≠ e := by
    rintro rfl
    exact ne (k.unique j)
  have m : w = d ∨ w = e := by
    have h1 := fun hc hd => @pf x d w a j.left l.left hc hd
    have h2 := fun hc hd => @pf x d w b j.left l.left hc hd
    have h3 := fun hc hd => @pf x e w a k.left l.left hc hd
    have h4 := fun hc hd => @pf x e w b k.left l.left hc hd
    have h5 := fun hc hd => @pf x d e a j.left k.left hc hd
    have h6 := fun hc hd => @pf x d e b j.left k.left hc hd
    grind
  rcases m with rfl | rfl
  · exact .inl (j.unique l)
  · exact .inr (k.unique l)

theorem path_closed (pf : G.Proper f) (L : Chain (G.Step f a b) x y)
    (hx : G.Tip f a b x) (hy : G.Tip f a b y) (ne : x ≠ y)
    (hz : L.On z) (s : G.Step f a b z v) : L.On v := by
  obtain ⟨i,hi,rfl⟩ := hz
  have hn := L.pos ne
  by_cases h0 : i = 0
  · subst i
    have h : G.Tip f a b (L.p 0) := L.start.symm ▸ hx
    exact ⟨1,hn,h.unique pf (L.step 0 hn) s⟩
  by_cases hl : i = L.n
  · subst i
    have h : G.Tip f a b (L.p L.n) := L.finish.symm ▸ hy
    have e := L.step (L.n-1) (by omega)
    rw [show L.n-1+1=L.n by omega] at e
    exact ⟨L.n-1,by omega,h.unique pf e.rev s⟩
  have e := L.step (i-1) (by omega)
  rw [show i-1+1=i by omega] at e
  have d := L.step i (by omega)
  have diff : L.p (i-1) ≠ L.p (i+1) :=
    fun eq => (show i-1 ≠ i+1 by omega) (L.inject _ _ (by omega) (by omega) eq)
  rcases Step.only_two pf e.rev d s diff with h | h
  · exact ⟨i-1,by omega,h.symm⟩
  · exact ⟨i+1,by omega,h.symm⟩

theorem two_tips (pf : G.Proper f) (xy : G.Reach f a b x y)
    (xz : G.Reach f a b x z) (hx : G.Tip f a b x) (hy : G.Tip f a b y)
    (hz : G.Tip f a b z) (ne : x ≠ y) : z = x ∨ z = y := by
  obtain ⟨L⟩ := xy
  obtain ⟨M⟩ := xz
  have inside := M.induction (P := L.On) L.left
    (fun _ _ hv s => path_closed pf L hx hy ne hv s)
  obtain ⟨i,hi,rfl⟩ := inside
  by_cases h0 : i = 0
  · exact .inl ((congrArg L.p h0).trans L.start)
  by_cases hl : i = L.n
  · exact .inr ((congrArg L.p hl).trans L.finish)
  have e := L.step (i-1) (by omega)
  rw [show i-1+1=i by omega] at e
  have eq := hz.unique pf e.rev (L.step i (by omega))
  have bad := L.inject _ _ (by omega) (by omega) eq
  omega

end Net
end Network
end

/- 4. Network/Kempe.lean -/
section
/-! Kempe interchanges and the matching property of minimum partial
colorings. No matching constraint is assumed on the defect class. -/
namespace Network.Net

open Hue
variable {V E C : Type} (G : Net V E) (f : Paint E) (a b : Hue) (P : V → Prop)

def Closed := ∀ ⦃x y⦄, P x → G.Step f a b x y → P y

noncomputable def interchange : Paint E :=
  fun e => by
    classical
    exact if ∃ x, G.I x e ∧ P x then (f e).map (swap a b) else f e

variable {G f a b P} {x y z : V} {e d s : E} {t : Hue}

theorem interchange_in (j : G.I x e) (h : P x) :
    G.interchange f a b P e = (f e).map (swap a b) := by
  classical
  exact if_pos ⟨_,j,h⟩

theorem interchange_out (cl : G.Closed f a b P) (j : G.I x e) (h : ¬ P x) :
    G.interchange f a b P e = f e := by
  classical
  unfold interchange
  split
  next h' =>
    obtain ⟨y,iy,hy⟩ := h'
    have j' : G.Join y e x := ⟨iy,j,fun he => h (he ▸ hy)⟩
    cases he : f e with
    | none => rfl
    | some c =>
      have ca : c ≠ a := fun eq => h (cl hy ⟨_,j',.inl (he.trans (congrArg some eq))⟩)
      have cb : c ≠ b := fun eq => h (cl hy ⟨_,j',.inr (he.trans (congrArg some eq))⟩)
      simp [swap_fixed ca cb]
  next => rfl

theorem interchange_hole : G.interchange f a b P e = none ↔ f e = none := by
  classical
  unfold interchange
  split <;> simp

theorem interchange_proper (cl : G.Closed f a b P) (pf : G.Proper f) :
    G.Proper (G.interchange f a b P) := by
  intro x e d t he hd ce cd
  by_cases hx : P x
  · rw [interchange_in he hx] at ce
    rw [interchange_in hd hx] at cd
    have ae : f e = some (swap a b t) := by
      simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap a b)) ce
    have ad : f d = some (swap a b t) := by
      simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap a b)) cd
    exact pf he hd ae ad
  · rw [interchange_out cl he hx] at ce
    rw [interchange_out cl hd hx] at cd
    exact pf he hd ce cd

theorem reach_closed (G : Net V E) (f : Paint E) (a b : Hue) (x : V) :
    G.Closed f a b (G.Reach f a b x) := fun _ _ h s => h.more s

namespace State
variable (S : G.State C)

/-- A hole cannot have its two missing colors in different components. -/
theorem connect (h : S.f e = none) (j : G.Join x e y)
    (mx : G.Missing S.f x b) (my : G.Missing S.f y a) : G.Reach S.f a b x y := by
  apply Classical.byContradiction
  intro hy
  let P := G.Reach S.f a b x
  let g := G.interchange S.f a b P
  have cl : G.Closed S.f a b P := reach_closed _ _ _ _ _
  have pf : G.Proper g := interchange_proper cl S.proper
  have mx' : G.Missing g x a := by
    intro u iu hu
    unfold g at hu
    rw [interchange_in iu (Reach.self _ _ _ _ _)] at hu
    apply mx _ iu
    simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap a b)) hu
  have my' : G.Missing g y a := by
    intro u iu hu
    unfold g at hu
    rw [interchange_out cl iu hy] at hu
    exact my _ iu hu
  have fill : G.Proper (put g e (some a)) := by
    apply Proper.put_some pf
    intro v iv d id _ hd
    rcases j.all iv with rfl | rfl
    · exact mx' _ id hd
    · exact my' _ id hd
  have sub : ∀ d, put g e (some a) d = none → S.f d = none := by
    intro d hd
    by_cases he : d = e
    · exact he.symm ▸ h
    · rw [put_off he] at hd
      exact interchange_hole.mp hd
  have bad := S.no_drop fill sub h
  simp at bad

theorem matching (i : G.I x e) (j : G.I x d) (he : S.f e = none)
    (hd : S.f d = none) : e = d := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨y,xy⟩ := G.other i
  obtain ⟨z,xz⟩ := G.other j
  have yz : y ≠ z := by
    intro h
    subst z
    exact ne (xy.same xz)
  obtain ⟨s,st⟩ := G.star i j ne
  obtain ⟨a,hs⟩ : ∃ a, S.f s = some a := by
    cases hp : S.f s with
    | some a => exact ⟨_,rfl⟩
    | none =>
      obtain ⟨b,hb⟩ := missing_at_hole xy.right he
      obtain ⟨u,iu,hu⟩ := S.other_uses he xy.rev hb
      rcases st.all _ iu with rfl | rfl | rfl <;> grind
  let b := if a = X then Y else X
  have ab : a ≠ b := by cases a <;> simp [b]
  let c := third a b
  have tri : Tri a b c := complete ab
  have miss : ∀ u, u ≠ a → G.Missing S.f x u := by
    intro u h
    exact st.missing (by simp [he]) (by simp [hd]) (by simp [hs,h.symm])
  have opposite : ∀ u v, G.Join x v u → S.f v = none → G.Missing S.f u a := by
    intro u v ju hv
    obtain ⟨w,iw,hw⟩ := S.other_uses hv ju (miss b ab.symm)
    obtain ⟨k,ik,hk⟩ := S.other_uses hv ju (miss c tri.2.1.symm)
    obtain ⟨m,star⟩ := G.star ju.right iw (by grind)
    have km : k = m :=
      ((star.all _ ik).resolve_left (by grind)).resolve_left (by have := tri.2.2; grind)
    subst k
    exact star.missing (by simp [hv]) (by simp [hw,ab.symm])
      (by simp [hk,tri.2.1.symm])
  have mx := miss b ab.symm
  have my := opposite y e xy he
  have mz := opposite z d xz hd
  have r1 := S.connect he xy mx my
  have r2 := S.connect hd xz mx mz
  exact (two_tips S.proper r1 r2 (.inr mx) (.inl my) (.inl mz) xy.ne).elim
    xz.ne.symm yz.symm

theorem no_other (i : G.I x e) (j : G.I x d) (he : S.f e = none) (ne : e ≠ d) :
    ∃ a, S.f d = some a := by
  cases hd : S.f d with
  | some a => exact ⟨a,rfl⟩
  | none => exact False.elim (ne (S.matching i j he hd))

#print axioms matching
end State
end Network.Net
end

/- 5. Selection/Base.lean -/
section
/-!
Combinatorial model of the defect cycles. A position x also indexes the
forward cycle edge {x, next x}. Types are X = 2, Y = 1 and Z = 0. A link
is a direct spoke to another cycle. Meet relates two positions at the
same shared center. A triple center gives all three pairs.
-/
namespace Selection

def walk {V : Type} (f : V → V) : Nat → V → V
  | 0, v => v
  | i+1, v => f (walk f i v)

theorem walk_succ {V : Type} (f : V → V) (k : Nat) (x : V) :
    walk f (k+1) x = walk f k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

theorem walk_add {V : Type} (f : V → V) (k j : Nat) (x : V) :
    walk f (k+j) x = walk f j (walk f k x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

/-- Disjoint nonempty cyclic orders, with odd periods and no period below five. -/
structure Board (V C : Type) where
  own : V → C
  rank : C → Nat
  bound : ∀ c, rank c ≤ 2
  point : ∀ c, ∃ x, own x = c
  next : V → V
  prev : V → V
  pn : ∀ x, prev (next x) = x
  np : ∀ x, next (prev x) = x
  onext : ∀ x, own (next x) = own x
  orbit : ∀ {x y}, own x = own y → ∃ i, walk next i x = y
  odd : ∀ x, ∃ k, walk next (2*k+1) x = x
  len1 : ∀ x, next x ≠ x
  len2 : ∀ x, next (next x) ≠ x
  link : V → V → Prop
  meet : V → V → Prop
  mark : V → Prop

namespace Board
variable {V C : Type} (b : Board V C)

def rk (x : V) := b.rank (b.own x)
def Adj (x y : V) := b.next x = y ∨ b.next y = x
def Two (x y : V) := b.next (b.next x) = y ∨ b.next (b.next y) = x
def Hit (e x : V) := x = e ∨ x = b.next e
def Near (e x : V) := b.Hit e x ∨ x = b.prev e ∨ x = b.next (b.next e)
def Linked (p : V) := ∃ q, b.link p q
def Shared (p : V) := ∃ q, b.meet p q
def Clean (p : V) := ¬b.Linked p ∧ ¬b.mark p ∧ ¬b.Shared p
def Down (p : V) := ∃ q, b.meet p q ∧ b.rk q < b.rk p
def Dense (c : C) := ∀ x, b.own x = c → b.Linked x ∨ b.Linked (b.next x)
def Partner (c d : C) := ∃ p q, b.own p = c ∧ b.own q = d ∧ b.link p q
def SetAside (c : C) := b.Dense c ∧ ∃ d, b.Partner c d ∧ b.Dense d
def Plain (e : V) := ∀ x, b.Hit e x → ¬b.Linked x ∧ ¬b.mark x
def Silent (e : V) := ∀ x, b.Hit e x → ¬b.Shared x
def Conflict (e f : V) :=
  (∃ p q, b.Hit e p ∧ b.link p q ∧ b.Near f q) ∨
  (∃ p q, b.Hit f p ∧ b.link p q ∧ b.Near e q) ∨
  (∃ p q, b.Hit e p ∧ b.meet p q ∧ b.Hit f q)

/-- Precisely the local information used in the selection proof. -/
structure Rules : Prop where
  link_sym : ∀ {x y}, b.link x y → b.link y x
  link_fun : ∀ {x y z}, b.link x y → b.link x z → y = z
  link_diff : ∀ {x y}, b.link x y → b.own x ≠ b.own y
  link_top : ∀ {x y}, b.link x y → b.rk x = 2
  len3 : ∀ {x}, b.Linked x ∨ b.Shared x → b.next (b.next (b.next x)) ≠ x
  meet_sym : ∀ {x y}, b.meet x y → b.meet y x
  meet_diff : ∀ {x y}, b.meet x y → b.rk x ≠ b.rk y
  meet_clique : ∀ {x y z}, b.meet x y → b.meet y z → x ≠ z → b.meet x z
  shared_free : ∀ {x}, b.Shared x → ¬ b.Linked x ∧ ¬ b.mark x
  mark_free : ∀ {x}, b.mark x → ¬ b.Linked x
  mark_adj : ∀ {x y}, b.Adj x y → b.mark x → b.Clean y
  mark_two : ∀ {x y}, b.Two x y → b.mark x → ¬ b.Linked y ∧ ¬ b.mark y
  link_adj : ∀ {x y}, b.Adj x y → b.Linked x → ¬ b.Shared y
  target : ∀ {x y u v}, b.Adj x y ∨ b.Two x y →
    b.link x u → b.link y v → b.own u = b.own v
  adj_types : ∀ {x y u v}, b.Adj x y → b.meet x u → b.meet y v → b.rk u = b.rk v
  adj_down : ∀ {x y u v}, b.Adj x y → b.meet x u → b.meet y v →
    b.rk u < b.rk x → b.own u = b.own v
  transfer : ∀ {x y u v p}, b.Adj x y → b.meet x u → b.meet y v →
    b.rk u = 2 → b.rk v = 2 → b.own u ≠ b.own v → b.Two u p →
    ¬ b.mark p ∧ ∀ q, b.link p q → b.own q = b.own v

attribute [simp] pn np onext

@[simp] theorem oprev (x : V) : b.own (b.prev x) = b.own x := by
  have h := b.onext (b.prev x)
  rw [b.np] at h
  exact h.symm

@[simp] theorem rn (x : V) : b.rk (b.next x) = b.rk x := by simp [rk]
@[simp] theorem rp (x : V) : b.rk (b.prev x) = b.rk x := by simp [rk]

theorem next_inj {x y : V} (h : b.next x = b.next y) : x = y := by
  simpa using congrArg b.prev h

theorem gap {x : V} : b.prev x ≠ b.next x := by
  intro h
  exact b.len2 x (h ▸ b.np x : b.next (b.next x) = x)

theorem adj_sym {x y : V} (h : b.Adj x y) : b.Adj y x := Or.symm h
theorem two_sym {x y : V} (h : b.Two x y) : b.Two y x := Or.symm h
theorem adj_next (x : V) : b.Adj x (b.next x) := .inl rfl
theorem adj_prev (x : V) : b.Adj (b.prev x) x := .inl (b.np x)
theorem two_next (x : V) : b.Two x (b.next (b.next x)) := .inl rfl
theorem left (x : V) : b.Hit x x := .inl rfl
theorem right (x : V) : b.Hit x (b.next x) := .inr rfl

theorem adj_diff {x y : V} (h : b.Adj x y) : x ≠ y := by
  rintro rfl
  exact b.len1 x (h.elim id id)

theorem adj_own {x y : V} (h : b.Adj x y) : b.own x = b.own y := by
  rcases h with rfl | rfl <;> simp

theorem hit_own {e x : V} (h : b.Hit e x) : b.own x = b.own e := by
  rcases h with rfl | rfl <;> simp

theorem near_own {e x : V} (h : b.Near e x) : b.own x = b.own e := by
  rcases h with h | rfl | rfl
  · exact b.hit_own h
  all_goals simp

theorem two_hit {e x y : V} (hx : b.Hit e x) (hy : b.Hit e y) (ne : x ≠ y) :
    b.Adj x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (ne rfl)
  · exact b.adj_next _
  · exact b.adj_sym (b.adj_next _)
  · exact False.elim (ne rfl)

theorem adj_hits {x y : V} (h : b.Adj x y) :
    ∃ e, b.Hit e x ∧ b.Hit e y ∧ ∀ z, b.Hit e z → z = x ∨ z = y := by
  rcases h with rfl | rfl
  · exact ⟨_, b.left _, b.right _, fun _ h => h⟩
  · exact ⟨_, b.right _, b.left _, fun _ h => Or.symm h⟩

theorem forward (P : V → Prop) {x y : V} (ho : b.own x = b.own y)
    (hx : P x) (step : ∀ z, b.own z = b.own x → P z → P (b.next z)) : P y := by
  obtain ⟨k,rfl⟩ := b.orbit ho
  suffices ∀ n, b.own (walk b.next n x) = b.own x ∧ P (walk b.next n x) from
    (this k).2
  intro n
  induction n with
  | zero => exact ⟨rfl,hx⟩
  | succ n ih => exact ⟨(b.onext _).trans ih.1, step _ ih.1 ih.2⟩

theorem same_shade (c : C) (P : V → Prop) :
    ∃ x, b.own x = c ∧ (P x ↔ P (b.next x)) := by
  obtain ⟨p,hp⟩ := b.point c
  apply Classical.byContradiction
  intro h
  have flip : ∀ x, b.own x = c → (P (b.next x) ↔ ¬ P x) := by
    intro x hx
    have hn : ¬(P x ↔ P (b.next x)) := fun ht => h ⟨x,hx,ht⟩
    grind
  have even : ∀ k, b.own (walk b.next (2*k) p) = c ∧
      (P (walk b.next (2*k) p) ↔ P p) := by
    intro k
    induction k with
    | zero => exact ⟨hp, .rfl⟩
    | succ k ih =>
      rw [Nat.mul_succ, walk, walk, b.onext, b.onext, flip _ ((b.onext _).trans ih.1),
          flip _ ih.1]
      exact ⟨ih.1, by rw [Classical.not_not, ih.2]⟩
  obtain ⟨k,hk⟩ := b.odd p
  have bad := flip _ (even k).1
  rw [show b.next (walk b.next (2*k) p) = p from hk, (even k).2] at bad
  exact iff_not_self bad

end Board
end Selection
end

/- 6. Network/Ring.lean -/
section
/-! Oriented odd cycles, indexed cyclically from zero. -/
namespace Network

open Selection

structure Wheel where
  n : Nat
  size : 3 ≤ n
  odd : ∃ k, n = 2*k+1

namespace Wheel

abbrev Pos (w : Wheel) := Fin w.n

variable (w : Wheel)
def first : w.Pos := ⟨0,Nat.lt_of_lt_of_le (by decide) w.size⟩
def last : w.Pos := ⟨w.n-1,by have := w.size; omega⟩

def next (i : w.Pos) : w.Pos :=
  if h : i.val+1 < w.n then ⟨i.val+1,h⟩ else w.first
def prev (i : w.Pos) : w.Pos :=
  if h : 0 < i.val then ⟨i.val-1,by omega⟩ else w.last

@[simp] theorem first_val : w.first.val = 0 := rfl
@[simp] theorem last_val : w.last.val = w.n-1 := rfl
@[simp] theorem next_last : w.next w.last = w.first := by
  have := w.size
  simp only [next,last_val]
  split
  · omega
  · rfl

@[simp] theorem prev_first : w.prev w.first = w.last := by simp [prev]

theorem next_val (i : w.Pos) : (w.next i).val =
    if i.val+1 < w.n then i.val+1 else 0 := by
  unfold next
  split <;> rfl

theorem prev_val (i : w.Pos) : (w.prev i).val =
    if 0 < i.val then i.val-1 else w.n-1 := by
  unfold prev
  split <;> rfl

@[simp] theorem np (i : w.Pos) : w.next (w.prev i) = i := by
  have := w.size
  apply Fin.ext
  rw [next_val,prev_val]
  split <;> split <;> omega

@[simp] theorem pn (i : w.Pos) : w.prev (w.next i) = i := by
  have := w.size
  apply Fin.ext
  rw [prev_val,next_val]
  split <;> split <;> omega

theorem next_ne (i : w.Pos) : w.next i ≠ i := by
  have := w.size
  intro he
  have h := congrArg Fin.val he
  rw [next_val] at h
  split at h <;> omega

theorem prev_ne (i : w.Pos) : w.prev i ≠ i := by
  intro h
  exact w.next_ne i (by simpa using (congrArg w.next h).symm)

theorem nx2 (i : w.Pos) : w.next (w.next i) ≠ i := by
  have := w.size
  intro he
  have h := congrArg Fin.val he
  simp only [next_val] at h
  split at h <;> split at * <;> omega

theorem nx3 (big : 5 ≤ w.n) (i : w.Pos) : w.next (w.next (w.next i)) ≠ i := by
  intro he
  have h : (w.next (w.next i)).val = (w.prev i).val := by
    simpa using congrArg Fin.val (congrArg w.prev he)
  simp only [next_val,prev_val] at h
  split at h <;> split at * <;> split at * <;> omega

theorem nx4 (big : 5 ≤ w.n) (i : w.Pos) :
    w.next (w.next (w.next (w.next i))) ≠ i := by
  intro he
  have h : (w.next (w.next i)).val = (w.prev (w.prev i)).val := by
    simpa using congrArg Fin.val (congrArg w.prev (congrArg w.prev he))
  simp only [next_val,prev_val] at h
  split at h <;> split at * <;> split at * <;> split at * <;> omega

theorem val_walk (k : Nat) (hk : k < w.n) : (walk w.next k w.first).val = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk, w.next_val, ih (by omega), if_pos hk]

theorem from_first (i : w.Pos) : walk w.next i.val w.first = i :=
  Fin.ext (w.val_walk _ i.isLt)

theorem period (i : w.Pos) : walk w.next w.n i = i := by
  have hl : walk w.next w.n w.first = w.first := by
    have hn := w.size
    rw [show w.n = (w.n-1)+1 by omega, walk,
      show walk w.next (w.n-1) w.first = w.last from w.from_first w.last, w.next_last]
  calc
    _ = walk w.next w.n (walk w.next i.val w.first) := congrArg _ (w.from_first i).symm
    _ = walk w.next (i.val+w.n) w.first := (walk_add _ _ _ _).symm
    _ = i := by rw [Nat.add_comm, walk_add, hl, w.from_first]

theorem orbit (i j : w.Pos) : ∃ k, walk w.next k i = j := by
  have hi := i.isLt
  refine ⟨(w.n-i.val)+j.val,?_⟩
  have h : walk w.next (w.n-i.val) i = w.first := by
    calc
      _ = walk w.next (w.n-i.val) (walk w.next i.val w.first) :=
        congrArg _ (w.from_first i).symm
      _ = walk w.next (i.val+(w.n-i.val)) w.first := (walk_add _ _ _ _).symm
      _ = w.first := by rw [show i.val+(w.n-i.val)=w.n by omega, w.period]
  rw [walk_add,h,w.from_first]

theorem propagate (P : w.Pos → Prop) (i : w.Pos) (hi : P i)
    (s : ∀ j, P j → P (w.next j)) (j : w.Pos) : P j := by
  obtain ⟨k,rfl⟩ := w.orbit i j
  induction k with
  | zero => exact hi
  | succ _ ih => exact s _ ih

end Wheel

namespace Net
variable {V E : Type} (G : Net V E)

structure Ring extends Wheel where
  v : toWheel.Pos → V
  arc : toWheel.Pos → E
  join : ∀ i, G.Join (v i) (arc i) (v (toWheel.next i))
  inj : Function.Injective v

namespace Ring
variable {G} (R : G.Ring)
abbrev Pos := R.toWheel.Pos

def On (x : V) := ∃ i, R.v i = x
def Has (e : E) := ∃ i, R.arc i = e

theorem incoming (i : R.Pos) : G.Join (R.v i) (R.arc (R.prev i)) (R.v (R.prev i)) := by
  simpa using (R.join (R.prev i)).rev

theorem arc_inj : Function.Injective R.arc := by
  intro i j eq
  have jn := R.join j
  rw [←eq] at jn
  rcases (R.join i).all jn.left with h | h
  · exact (R.inj h).symm
  · have e := R.inj h
    subst j
    have hi := R.join i
    have hn := R.join (R.next i)
    rw [←eq] at hn
    exact False.elim (R.nx2 i (R.inj (hi.rev.unique hn)))

theorem two_arcs {i j : R.Pos} (h : G.I (R.v i) (R.arc j)) :
    j = i ∨ j = R.prev i := by
  rcases (R.join j).all h with he | he
  · exact .inl (R.inj he).symm
  · have hj := R.inj he
    exact .inr (by simp [hj])

theorem has_on {e : E} {x : V} (h : R.Has e) (i : G.I x e) : R.On x := by
  obtain ⟨j,rfl⟩ := h
  rcases (R.join j).all i with e | e <;> exact ⟨_,e.symm⟩

theorem third_exists (i : R.Pos) : ∃ s, G.Star (R.v i) (R.arc (R.prev i)) (R.arc i) s :=
  G.star (R.incoming i).left (R.join i).left (fun e => R.prev_ne i (R.arc_inj e))

noncomputable def spoke (i : R.Pos) := Classical.choose (R.third_exists i)

theorem star (i : R.Pos) : G.Star (R.v i) (R.arc (R.prev i)) (R.arc i) (R.spoke i) :=
  Classical.choose_spec (R.third_exists i)

theorem not_arc (i : R.Pos) : ¬ R.Has (R.spoke i) := by
  rintro ⟨j,h⟩
  have hj : G.I (R.v i) (R.arc j) := h.symm ▸ (R.star i).r
  rcases R.two_arcs hj with rfl | rfl
  · exact (R.star _).mr h
  · exact (R.star _).lr h

theorem outer_exists (i : R.Pos) : ∃ y, G.Join (R.v i) (R.spoke i) y :=
  G.other (R.star i).r

noncomputable def out (i : R.Pos) := Classical.choose (R.outer_exists i)

theorem outer (i : R.Pos) : G.Join (R.v i) (R.spoke i) (R.out i) :=
  Classical.choose_spec (R.outer_exists i)

end Ring
end Net
end Network
end

/- 7. Network/Alternating.lean -/
section
/-!
Extract the odd ring associated with a hole. Initially the spoke condition
permits other defects. Rotation will rule them out.
-/
namespace Network.Net

open Hue
variable {V E C : Type} {G : Net V E}

/-- R has exactly one uncolored cycle edge e. All other cycle edges
avoid the type a, and all spokes are blank or have type a. -/
structure Runs (R : G.Ring) (f : Paint E) (e : E) (a : Hue) : Prop where
  has : R.Has e
  blank : f e = none
  only : ∀ i, f (R.arc i) = none → R.arc i = e
  avoid : ∀ i, f (R.arc i) ≠ some a
  outside : ∀ i, f (R.spoke i) = none ∨ f (R.spoke i) = some a

variable {a b c : Hue} {e : E} {x y : V} {f : Paint E}

theorem Runs.make {R : G.Ring} (pf : G.Proper f)
    (pal : Tri c a b) (j : G.Join x e y)
    (mx : G.Missing f x b) (my : G.Missing f y a)
    (has : R.Has e) (h : f e = none)
    (rest : ∀ i, R.arc i = e ∨ f (R.arc i) = some a ∨ f (R.arc i) = some b) :
    Runs R f e c := by
  refine ⟨has,h,?_,?_,?_⟩
  · intro i hi
    rcases rest i with t | t | t <;> grind
  · intro i hi
    have ca := pal.1
    have cb := pal.2.1
    rcases rest i with t | t | t <;> grind
  · intro i
    cases hs : f (R.spoke i) with
    | none => exact .inl rfl
    | some t =>
      let s := R.star i
      have prevent : ∀ z, G.Missing f (R.v i) z →
          t ≠ z := fun z m eq => m _ s.r (hs.trans (congrArg some eq))
      have left : R.arc (R.prev i) = e ∨
          (f (R.arc (R.prev i)) = some a ∧ t ≠ a) ∨
          (f (R.arc (R.prev i)) = some b ∧ t ≠ b) := by
        rcases rest (R.prev i) with he | he | he
        · exact .inl he
        · exact .inr (.inl ⟨he,Proper.diff pf s.r s.l s.lr.symm hs he⟩)
        · exact .inr (.inr ⟨he,Proper.diff pf s.r s.l s.lr.symm hs he⟩)
      have right : R.arc i = e ∨ (f (R.arc i) = some a ∧ t ≠ a) ∨
          (f (R.arc i) = some b ∧ t ≠ b) := by
        rcases rest i with he | he | he
        · exact .inl he
        · exact .inr (.inl ⟨he,Proper.diff pf s.r s.m s.mr.symm hs he⟩)
        · exact .inr (.inr ⟨he,Proper.diff pf s.r s.m s.mr.symm hs he⟩)
      right
      apply congrArg some
      have sep := s.lm
      have ca := fun ha hb => s.lm (pf s.l s.m (a := a) ha hb)
      have cb := fun ha hb => s.lm (pf s.l s.m (a := b) ha hb)
      have ends : G.I (R.v i) e → t = c := by
        intro he
        rcases j.all he with h1 | h1
        · have m : G.Missing f (R.v i) b := h1.symm ▸ mx
          have tb := prevent _ m
          have nl := m _ s.l
          have nr := m _ s.m
          have cover := pal.all t
          grind
        · have m : G.Missing f (R.v i) a := h1.symm ▸ my
          have ta := prevent _ m
          have nl := m _ s.l
          have nr := m _ s.m
          have cover := pal.all t
          grind
      rcases left with he | ha | hb
      · exact ends (he ▸ s.l)
      · rcases right with he | ha' | hb'
        · exact ends (he ▸ s.m)
        · exact False.elim (ca ha.1 ha'.1)
        · exact ((pal.all t).resolve_right (fun h => h.elim ha.2 hb'.2))
      · rcases right with he | ha' | hb'
        · exact ends (he ▸ s.m)
        · exact ((pal.all t).resolve_right (fun h => h.elim ha'.2 hb.2))
        · exact False.elim (cb hb.1 hb'.1)

/-- Path edges in order. -/
structure Along (L : Chain (G.Step f a b) x y) (d : Nat → E) : Prop where
  join : ∀ i, i < L.n → G.Join (L.p i) (d i) (L.p (i+1))
  paint : ∀ i, i < L.n → f (d i) = some a ∨ f (d i) = some b

namespace Along
variable {L : Chain (G.Step f a b) x y} {d : Nat → E}

theorem exists_edges (L : Chain (G.Step f a b) x y) (e : E) : ∃ d, Along L d := by
  classical
  let d := fun i => if h : i < L.n then Classical.choose (L.step i h) else e
  refine ⟨d,?_,?_⟩
  · intro i hi
    simp only [d,dif_pos hi]
    exact (Classical.choose_spec (L.step i hi)).1
  · intro i hi
    simp only [d,dif_pos hi]
    exact (Classical.choose_spec (L.step i hi)).2

theorem even (A : Along L d) (pf : G.Proper f) (ne : x ≠ y)
    (mx : G.Missing f x b) (my : G.Missing f y a) : L.n % 2 = 0 := by
  have pos := L.pos ne
  have alt : ∀ i, i < L.n → (i % 2 = 0 → f (d i) = some a) ∧
      (i % 2 = 1 → f (d i) = some b) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have ix := (A.join _ hi).left
      rw [L.start] at ix
      exact ⟨fun _ => (A.paint _ hi).resolve_right (mx _ ix),fun h => by omega⟩
    | succ i ih =>
      intro hi
      have h := ih (by omega)
      have left := A.join i (by omega)
      have right := A.join _ hi
      have diff : d i ≠ d (i+1) := by
        intro eq
        rw [←eq] at right
        have he := left.rev.unique right
        have absurd := L.inject _ _ (by omega) (by omega) he
        omega
      have hp := A.paint _ hi
      constructor
      · intro h0
        exact hp.resolve_right (fun hb =>
          diff (pf left.right right.left (h.2 (by omega)) hb))
      · intro h1
        exact hp.resolve_left (fun ha =>
          diff (pf left.right right.left (h.1 (by omega)) ha))
  have iy := (A.join (L.n-1) (by omega)).right
  rw [show L.n-1+1=L.n by omega,L.finish] at iy
  have bad : (L.n-1)%2 ≠ 0 :=
    fun he => my _ iy ((alt _ (by omega)).1 he)
  omega

theorem ring (A : Along L d) (pf : G.Proper f) (pal : Tri c a b)
    (j : G.Join x e y) (mx : G.Missing f x b) (my : G.Missing f y a) (h : f e = none) :
    ∃ R : G.Ring, Runs R f e c := by
  have pos := L.pos j.ne
  have even := A.even pf j.ne mx my
  let w : Wheel := ⟨L.n+1,by omega,L.n/2,by omega⟩
  let node := fun i : w.Pos => L.p i.val
  let arc := fun i : w.Pos => if i.val < L.n then d i.val else e
  have edge : ∀ i, G.Join (node i) (arc i) (node (w.next i)) := by
    intro i
    have hi : i.val < L.n+1 := i.isLt
    by_cases hh : i.val < L.n
    · have eq : (w.next i).val = i.val+1 :=
        (w.next_val i).trans (if_pos (show i.val+1 < L.n+1 by omega))
      simp only [node,arc,if_pos hh,eq]
      exact A.join _ hh
    · have il : i.val = L.n := by omega
      have eq : (w.next i).val = 0 :=
        (w.next_val i).trans (if_neg (show ¬ i.val+1 < L.n+1 by omega))
      simp only [node,arc,if_neg hh,eq,il,L.finish,L.start]
      exact j.rev
  have inj : Function.Injective node := by
    intro i k eq
    have hi : i.val < L.n+1 := i.isLt
    have hk : k.val < L.n+1 := k.isLt
    exact Fin.ext (L.inject i.val k.val (by omega) (by omega) eq)
  let R : G.Ring := ⟨w,node,arc,edge,inj⟩
  have has : R.Has e := ⟨w.last,by
    change arc w.last = e
    simp [arc,w]⟩
  refine ⟨R,Runs.make pf pal j mx my has h ?_⟩
  intro i
  change arc i = e ∨ f (arc i) = some a ∨ f (arc i) = some b
  unfold arc
  split
  next hi => exact .inr (A.paint _ hi)
  next => exact .inl rfl

end Along

namespace State
variable (S : G.State C)

theorem ring (i : C) : ∃ (R : G.Ring) (c : Hue), Runs R S.f (S.hole i) c := by
  have hole := S.uncolored i
  obtain ⟨x,y,j⟩ := S.ends hole
  obtain ⟨b,mx⟩ := missing_at_hole j.left hole
  obtain ⟨a,my⟩ := missing_at_hole j.right hole
  obtain ⟨u,iu,cu⟩ := S.other_uses hole j mx
  have ab : a ≠ b := fun he => my _ iu (he.symm ▸ cu)
  obtain ⟨L⟩ := S.connect hole j mx my
  obtain ⟨d,A⟩ := Along.exists_edges L (S.hole i)
  obtain ⟨R,h⟩ := A.ring S.proper (complete ab).rotate.rotate j mx my hole
  exact ⟨R,_,h⟩

#print axioms ring
end State
end Network.Net
end

/- 8. Network/Slide.lean -/
section
/-! One step of a rotation. Only the old and the new blank edge change. -/
namespace Network.Net

open Hue
variable {V E C : Type} {G : Net V E} {S T : G.State C} {R : G.Ring}
  {k : C} {a b c : Hue} {i : R.Pos}

namespace State
variable (S : G.State C)

/-- Replace the hole with index k. All other hole labels remain in place. -/
theorem move (k : C) (d : E) (g : Paint E) (pf : G.Proper g)
    (old : g (S.hole k) ≠ none) (same : ∀ e, e ≠ S.hole k → e ≠ d → g e = S.f e) :
    ∃ T : G.State C, T.f = g ∧ T.hole k = d ∧ ∀ j, j ≠ k → T.hole j = S.hole j := by
  classical
  let t := fun j => if j = k then d else S.hole j
  have cov : Covers g t := by
    intro e h
    by_cases ed : e = d
    · exact ⟨k,by simp [t,ed]⟩
    have ne : e ≠ S.hole k := fun he => old (he ▸ h)
    rw [same _ ne ed] at h
    obtain ⟨j,hj⟩ := S.covers e h
    have jk : j ≠ k := fun he => ne ((congrArg S.hole he).symm.trans hj).symm
    exact ⟨j,by simp [t,jk,hj]⟩
  exact ⟨⟨g,t,S.opt,pf,cov⟩,rfl,if_pos rfl,fun _ h => if_neg h⟩

end State

namespace Runs

theorem profile (run : Runs R S.f (S.hole k) a) (gap : R.arc i = S.hole k) :
    ∃ b c, Tri a b c ∧ S.f (R.arc (R.prev i)) = some b ∧
      S.f (R.arc (R.next i)) = some c ∧
      G.Missing S.f (R.v i) c ∧ G.Missing S.f (R.v (R.next i)) b := by
  have st := R.star i
  have st' := R.star (R.next i)
  rw [R.pn] at st'
  have h : S.f (R.arc i) = none := by rw [gap,run.blank]
  obtain ⟨b,prev⟩ := S.no_other st.m st.l h st.lm.symm
  have ab : a ≠ b := fun he => run.avoid _ (he.symm ▸ prev)
  let c := third a b
  have tri : Tri a b c := complete ab
  have miss : G.Missing S.f (R.v i) c := by
    apply st.missing
    · simp [prev,tri.2.2]
    · simp [h]
    · rcases run.outside i with hs | hs <;> simp [hs,tri.2.1]
  obtain ⟨e,ie,he⟩ := S.other_uses h (R.join i) miss
  have e2 : e = R.arc (R.next i) := by
    rcases st'.all _ ie with heq | heq | heq
    · rw [heq,h] at he
      contradiction
    · exact heq
    · rw [heq] at he
      rcases run.outside (R.next i) with hs | hs
      · rw [hs] at he
        contradiction
      · exact False.elim (tri.2.1 (Option.some.inj (hs.symm.trans he)))
  subst e
  refine ⟨b,c,tri,prev,he,miss,?_⟩
  apply st'.missing
  · simp [h]
  · simp [he,tri.2.2.symm]
  · rcases run.outside (R.next i) with hs | hs <;> simp [hs,ab]

theorem slide (run : Runs R S.f (S.hole k) a) (gap : R.arc i = S.hole k) :
    ∃ T : G.State C, Runs R T.f (T.hole k) a ∧ T.hole k = R.arc (R.next i) ∧
      (∀ j, j ≠ k → T.hole j = S.hole j) ∧
      (∀ e, e ≠ R.arc i → e ≠ R.arc (R.next i) → T.f e = S.f e) ∧
      T.f (R.arc i) = S.f (R.arc (R.next i)) := by
  obtain ⟨b,c,tri,_,col,mx,_⟩ := run.profile gap
  let u := R.arc i
  let d := R.arc (R.next i)
  let g := put (put S.f d none) u (some c)
  have du : d ≠ u := fun he => R.next_ne i (R.arc_inj he)
  have gu : g u = some c := put_at _ _ _
  have gd : g d = none := (put_off du _ _).trans (put_at _ _ _)
  have same : ∀ e, e ≠ u → e ≠ d → g e = S.f e :=
    fun _ h1 h2 => (put_off h1 _ _).trans (put_off h2 _ _)
  have pf : G.Proper g := by
    apply Proper.put_some (Proper.put_none S.proper d)
    intro v iv e ie _ he
    have ed : e ≠ d := by
      intro eq
      rw [eq,put_at] at he
      contradiction
    rw [put_off ed] at he
    rcases (R.join i).all iv with eq | eq
    · exact mx _ (eq ▸ ie) he
    · exact ed (S.proper (eq ▸ ie) (R.join (R.next i)).left he col)
  have gap' : u = S.hole k := gap
  have old : g (S.hole k) ≠ none := by rw [←gap',gu]; simp
  obtain ⟨T,fT,hT,rest⟩ := S.move k d g pf old (by rw [←gap']; exact same)
  refine ⟨T,?_,hT,rest,?_,?_⟩
  · rw [hT,fT]
    refine ⟨⟨R.next i,rfl⟩,gd,?_,?_,?_⟩
    · intro l he
      by_cases eq : R.arc l = d
      · exact eq
      have ne : R.arc l ≠ u := by
        intro eq'
        rw [eq',gu] at he
        contradiction
      rw [same _ ne eq] at he
      exact False.elim (ne ((run.only _ he).trans gap.symm))
    · intro l
      by_cases eq : R.arc l = u
      · rw [eq,gu]
        simp [tri.2.1.symm]
      by_cases ed : R.arc l = d
      · rw [ed,gd]
        simp
      rw [same _ eq ed]
      exact run.avoid _
    · intro l
      have nu : R.spoke l ≠ u := fun h => R.not_arc l ⟨i,h.symm⟩
      have nd : R.spoke l ≠ d := fun h => R.not_arc l ⟨R.next i,h.symm⟩
      rw [same _ nu nd]
      exact run.outside _
  · rw [fT]
    exact same
  · rw [fT,col]
    exact gu

/-- Any edge of the ring can be made the defect. -/
theorem rotate (run : Runs R S.f (S.hole k) a) (j : R.Pos) :
    ∃ T : G.State C, Runs R T.f (T.hole k) a ∧ T.hole k = R.arc j ∧
      (∀ l, l ≠ k → T.hole l = S.hole l) ∧ (∀ e, ¬ R.Has e → T.f e = S.f e) := by
  obtain ⟨i,gap⟩ := run.has
  let P := fun j => ∃ T : G.State C, Runs R T.f (T.hole k) a ∧ T.hole k = R.arc j ∧
      (∀ l, l ≠ k → T.hole l = S.hole l) ∧ (∀ e, ¬ R.Has e → T.f e = S.f e)
  apply R.propagate P i ⟨S,run,gap.symm,fun _ _ => rfl,fun _ _ => rfl⟩ _ j
  rintro l ⟨T,r,h,g,q⟩
  obtain ⟨U,t,u,other,same,_⟩ := r.slide h.symm
  refine ⟨U,t,u,fun m hn => (other m hn).trans (g m hn),?_⟩
  intro e he
  exact (same e (fun eq => he ⟨_,eq.symm⟩) (fun eq => he ⟨_,eq.symm⟩)).trans (q e he)

theorem untouched (run : Runs R S.f (S.hole k) a) {l : C} (ne : l ≠ k)
    (p : R.Pos) : ¬ G.I (R.v p) (S.hole l) := by
  intro il
  obtain ⟨T,_,gap,other,_⟩ := run.rotate p
  rw [←other l ne] at il
  have ip : G.I (R.v p) (T.hole k) := gap.symm ▸ (R.join p).left
  exact ne (T.injective (T.matching il ip (T.uncolored l) (T.uncolored k)))

theorem spoke_color (run : Runs R S.f (S.hole k) a) (i : R.Pos) :
    S.f (R.spoke i) = some a := by
  apply (run.outside i).resolve_left
  intro h
  obtain ⟨l,hl⟩ := S.covers _ h
  by_cases eq : l = k
  · subst l
    exact R.not_arc i (hl ▸ run.has)
  · exact run.untouched eq i (hl.symm ▸ (R.star i).r)

#print axioms spoke_color
end Runs
end Network.Net
end

/- 9. Network/Disjoint.lean -/
section
/-! Moving a hole up to first contact forces disjointness. -/
namespace Network.Net

variable {V E C : Type} {G : Net V E} {S T : G.State C} {R Q : G.Ring}
  {k l : C} {a b : Hue} {i : R.Pos}

namespace Runs

/-- A change away from all arcs of Q preserves that ring provided
spokes can only keep their color or become blank. -/
theorem keep {f g : Paint E} {e : E} (h : Runs Q f e a)
    (arcs : ∀ j, g (Q.arc j) = f (Q.arc j))
    (spokes : ∀ j, g (Q.spoke j) = none ∨ g (Q.spoke j) = f (Q.spoke j)) :
    Runs Q g e a := by
  refine ⟨h.has,?_,?_,?_,?_⟩
  · obtain ⟨j,hj⟩ := h.has
    rw [←hj,arcs,hj,h.blank]
  · intro j
    rw [arcs]
    exact h.only j
  · intro j
    rw [arcs]
    exact h.avoid j
  · intro j
    rcases spokes j with hj | hj
    · exact .inl hj
    · rw [hj]
      exact h.outside j

theorem stay (q : Runs Q S.f (S.hole l) b) (ne : k ≠ l)
    (gap : R.arc i = S.hole k) (new : T.hole k = R.arc (R.next i))
    (still : T.hole l = S.hole l)
    (same : ∀ e, e ≠ R.arc i → e ≠ R.arc (R.next i) → T.f e = S.f e) :
    Runs Q T.f (T.hole l) b := by
  rw [still]
  apply q.keep
  · intro j
    apply same
    · intro he
      exact q.untouched ne j ((he.trans gap) ▸ (Q.join j).left)
    · intro he
      have on' := Q.has_on (show Q.Has (R.arc (R.next i)) from ⟨j,he⟩) (R.join (R.next i)).left
      obtain ⟨u,hu⟩ := on'
      have hj := (R.join i).right
      rw [gap,←hu] at hj
      exact q.untouched ne u hj
  · intro j
    have diff : Q.spoke j ≠ R.arc i :=
      fun h => q.untouched ne j ((h.trans gap) ▸ (Q.star j).r)
    by_cases eq : Q.spoke j = R.arc (R.next i)
    · left
      rw [eq,←new,T.uncolored]
    · exact .inr (same _ diff eq)

theorem disjoint (r : Runs R S.f (S.hole k) a) (q : Runs Q S.f (S.hole l) b)
    (ne : k ≠ l) (i : R.Pos) (j : Q.Pos) : R.v i ≠ Q.v j := by
  obtain ⟨u,gu⟩ := r.has
  let P := fun p => ∃ T : G.State C, Runs R T.f (T.hole k) a ∧
    T.hole k = R.arc p ∧ Runs Q T.f (T.hole l) b
  have init : P u := ⟨S,r,gu.symm,q⟩
  have step : ∀ p, P p → P (R.next p) := by
    rintro p ⟨U,ur,hu,uq⟩
    obtain ⟨T,tr,t,other,same,_⟩ := ur.slide hu.symm
    exact ⟨T,tr,t,uq.stay ne hu.symm t (other _ ne.symm) same⟩
  obtain ⟨T,_,t,tq⟩ := R.propagate P u init step i
  intro eq
  have hj := (R.join i).left
  rw [eq,←t] at hj
  exact tq.untouched ne j hj

theorem unaltered (r : Runs R S.f (S.hole k) a) (q : Runs Q S.f (S.hole l) b)
    (ne : k ≠ l) (still : T.hole l = S.hole l)
    (same : ∀ e, ¬ R.Has e → T.f e = S.f e) :
    Runs Q T.f (T.hole l) b := by
  have aux : ∀ j e, G.I (Q.v j) e → T.f e = S.f e := by
    intro j e ie
    apply same
    intro h
    obtain ⟨i,eq⟩ := R.has_on h ie
    exact r.disjoint q ne i j eq
  rw [still]
  exact q.keep (fun j => aux j _ (Q.join j).left)
    (fun j => .inr (aux j _ (Q.star j).r))

#print axioms disjoint
end Runs

/-- Labelled collection of alternating cycles. -/
structure Family (S : G.State C) where
  ring : C → G.Ring
  hue : C → Hue
  runs : ∀ k, Runs (ring k) S.f (S.hole k) (hue k)

theorem State.family (S : G.State C) : Nonempty (Family S) := by
  let R := fun k => Classical.choose (S.ring k)
  have aux := fun k => Classical.choose_spec (S.ring k)
  exact ⟨R,fun k => Classical.choose (aux k),fun k => Classical.choose_spec (aux k)⟩

namespace Family

variable (A : Family S)

structure Prepared (T : G.State C) : Prop where
  runs : ∀ k, Runs (A.ring k) T.f (T.hole k) (A.hue k)
  external : ∀ e, (∀ k, ¬(A.ring k).Has e) → T.f e = S.f e

theorem initial : A.Prepared S := ⟨A.runs,fun _ _ => rfl⟩

theorem Prepared.advance {A : Family S} (pt : A.Prepared T) {U : G.State C}
    (k : C) (new : Runs (A.ring k) U.f (U.hole k) (A.hue k))
    (other : ∀ l, l ≠ k → U.hole l = T.hole l)
    (same : ∀ e, ¬ (A.ring k).Has e → U.f e = T.f e) : A.Prepared U := by
  refine ⟨?_,fun e h => (same _ (h k)).trans (pt.external e h)⟩
  intro l
  by_cases eq : l = k
  · subst l
    exact new
  · exact (pt.runs k).unaltered (pt.runs l) (Ne.symm eq) (other l eq) same

theorem Prepared.rotate {A : Family S} (pt : A.Prepared T) (k : C)
    (i : (A.ring k).Pos) :
    ∃ U : G.State C, A.Prepared U ∧ U.hole k = (A.ring k).arc i ∧
      (∀ l, l ≠ k → U.hole l = T.hole l) ∧
      (∀ e, ¬ (A.ring k).Has e → U.f e = T.f e) := by
  obtain ⟨U,r,h,other,same⟩ := (pt.runs k).rotate i
  exact ⟨U,pt.advance k r other same,h,other,same⟩

end Family
end Network.Net
end

/- 10. Network/Geometry.lean -/
section
/-! Local geometry in the ambient graph, independent of starting points
or orientations of the cycles. -/
namespace Network.Net

variable {V E C : Type} {G : Net V E} {S T : G.State C}
  {x y z u v : V} {e d : E} {a b c : Hue} {k l : C}

namespace Ring

variable (R : G.Ring)

def Side (x y : V) := ∃ e, G.Join x e y ∧ R.Has e
def Arm (x z : V) := R.On x ∧ ∃ e, G.Join x e z ∧ ¬R.Has e
def Apart (x z : V) := x ≠ z ∧ ∃ y, R.Side x y ∧ R.Side y z

theorem side (i : R.Pos) : R.Side (R.v i) (R.v (R.next i)) := ⟨_,R.join i,i,rfl⟩

theorem arm (i : R.Pos) : R.Arm (R.v i) (R.out i) :=
  ⟨⟨_,rfl⟩,_,R.outer i,R.not_arc i⟩

theorem out_edge (i : R.Pos) (h : G.I (R.v i) e) (off : ¬R.Has e) : e = R.spoke i :=
  (((R.star i).all _ h).resolve_left (fun he => off ⟨_,he.symm⟩)).resolve_left
    (fun he => off ⟨_,he.symm⟩)

theorem on_not_leaf (h : R.On x) : ¬G.Leaf x := by
  obtain ⟨i,rfl⟩ := h
  exact (R.star i).not_leaf

variable {R}

theorem Side.rev (h : R.Side x y) : R.Side y x := by
  obtain ⟨e,j,p⟩ := h
  exact ⟨e,j.rev,p⟩

theorem Side.onL (h : R.Side x y) : R.On x := by
  obtain ⟨_,j,h⟩ := h
  exact R.has_on h j.left

theorem Side.onR (h : R.Side x y) : R.On y := h.rev.onL

theorem Side.ne (h : R.Side x y) : x ≠ y := by
  obtain ⟨_,j,_⟩ := h
  exact j.ne

theorem Side.locate (h : R.Side x y) :
    ∃ i, (R.v i = x ∧ R.v (R.next i) = y) ∨ (R.v i = y ∧ R.v (R.next i) = x) := by
  obtain ⟨_,j,⟨i,rfl⟩⟩ := h
  have n := R.join i
  refine ⟨i,?_⟩
  rcases n.all j.left with eq | eq
  · subst x
    exact .inl ⟨rfl,j.unique n⟩
  · subst x
    exact .inr ⟨j.unique n.rev,rfl⟩

theorem Side.mem (h : R.Side x y) (j : G.Join x e y) : R.Has e := by
  obtain ⟨_,k,m⟩ := h
  exact (k.same j) ▸ m

theorem Apart.rev (h : R.Apart x z) : R.Apart z x := by
  obtain ⟨ne,y,i,j⟩ := h
  exact ⟨ne.symm,y,j.rev,i.rev⟩

theorem Arm.ne (h : R.Arm x z) : x ≠ z := by
  obtain ⟨_,_,j,_⟩ := h
  exact j.ne

theorem Arm.off (h : R.Arm x z) (j : G.Join x e z) : ¬R.Has e := by
  obtain ⟨_,_,u,t⟩ := h
  exact (u.same j) ▸ t

theorem Arm.unique (h : R.Arm x z) (g : R.Arm x y) : z = y := by
  obtain ⟨⟨i,rfl⟩,e,j,o⟩ := h
  obtain ⟨_,d,k,n⟩ := g
  have eq := (R.out_edge i j.left o).trans (R.out_edge i k.left n).symm
  subst d
  exact k.unique j

theorem Arm.not_side (h : R.Arm x z) : ¬R.Side x z := by
  rintro ⟨e,j,m⟩
  exact h.off j m

theorem Arm.adj (h : R.Arm x z) : G.Adj x z := by
  obtain ⟨_,e,j,_⟩ := h
  exact ⟨e,j⟩

theorem Arm.not_leaf (h : R.Arm x z) : ¬G.Leaf x := R.on_not_leaf h.1

theorem Arm.hue (h : R.Arm x z) (run : Runs R S.f (S.hole k) a)
    (j : G.Join x e z) : S.f e = some a := by
  obtain ⟨i,eq⟩ := h.1
  subst x
  rw [R.out_edge i j.left (h.off j)]
  exact run.spoke_color i

theorem Side.avoid (h : R.Side x y) (run : Runs R S.f (S.hole k) a)
    (j : G.Join x e y) : S.f e ≠ some a := by
  obtain ⟨i,rfl⟩ := h.mem j
  exact run.avoid i

theorem Side.colored (h : R.Side x y) (run : Runs R S.f (S.hole k) a)
    (j : G.Join x e y) (ne : e ≠ S.hole k) : ∃ t, S.f e = some t ∧ t ≠ a := by
  cases he : S.f e with
  | none =>
    obtain ⟨i,hg⟩ := h.mem j
    exact False.elim (ne (hg.symm.trans (run.only i (hg.symm ▸ he))))
  | some t => exact ⟨t,rfl,fun ht => h.avoid run j (ht ▸ he)⟩

theorem from_color (run : Runs R S.f (S.hole k) a) (onx : R.On x)
    (j : G.Join x e y) (he : S.f e = some a) : R.Arm x y := by
  refine ⟨onx,e,j,?_⟩
  rintro ⟨i,rfl⟩
  exact run.avoid i he

theorem to_side (run : Runs R S.f (S.hole k) a) (onx : R.On x)
    (j : G.Join x e y) (he : S.f e ≠ some a) : R.Side x y := by
  refine ⟨e,j,?_⟩
  apply Classical.byContradiction
  intro h
  exact he (Arm.hue (show R.Arm x y from ⟨onx,_,j,h⟩) run j)

end Ring

namespace Family
variable (A : Family S)

def Outside (v : V) := ∀ k, ¬(A.ring k).On v

theorem owner (h : (A.ring k).On x) (g : (A.ring l).On x) : k = l := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,hj⟩ := g
  exact Classical.byContradiction fun ne =>
    (A.runs k).disjoint (A.runs l) ne i j hj.symm

theorem other_arm (h : (A.ring k).Arm x y) (on' : (A.ring l).On y) :
    (A.ring l).Arm y x := by
  obtain ⟨hx,e,j,off⟩ := h
  refine ⟨on',e,j.rev,?_⟩
  intro has
  have eq := A.owner hx ((A.ring l).has_on has j.left)
  exact off (eq.symm ▸ has)

theorem same_type (h : (A.ring k).Arm x y) (on' : (A.ring l).On y) :
    A.hue k = A.hue l := by
  obtain ⟨e,j⟩ := h.adj
  exact Option.some.inj ((h.hue (A.runs k) j).symm.trans
    ((A.other_arm h on').hue (A.runs l) j.rev))

theorem shared_out (h : (A.ring k).Arm x z) (g : (A.ring l).Arm y z)
    (ne : x ≠ y) : A.Outside z := by
  intro m onz
  exact ne ((A.other_arm h onz).unique (A.other_arm g onz))

theorem diff_type (h : (A.ring k).Arm x z) (g : (A.ring l).Arm y z)
    (ne : x ≠ y) : A.hue k ≠ A.hue l := by
  obtain ⟨e,j⟩ := h.adj
  obtain ⟨d,w⟩ := g.adj
  apply Proper.diff S.proper j.right w.right _ (h.hue (A.runs k) j) (g.hue (A.runs l) w)
  rintro rfl
  exact ne (w.rev.unique j.rev)

theorem diff_cycle (h : (A.ring k).Arm x z) (g : (A.ring l).Arm y z)
    (ne : x ≠ y) : k ≠ l := fun eq => A.diff_type h g ne (congrArg A.hue eq)

theorem leaf_out (leaf : G.Leaf z) : A.Outside z :=
  fun j on' => (A.ring j).on_not_leaf on' leaf

theorem unique_source (h : (A.ring k).Arm x z) (g : (A.ring k).Arm y z) :
    x = y := Classical.byContradiction fun ne => A.diff_cycle h g ne rfl

end Family
end Network.Net
end

/- 11. Network/Prepare.lean -/
section
/-! Choose either order of the two alternating colors at a hole, preserving
all prepared data on the other rings. -/
namespace Network.Net
open Hue

variable {V E C : Type} {G : Net V E} {S T U : G.State C} {R : G.Ring}
  {k l : C} {x y z : V} {a b c : Hue} {e : E}

namespace State
variable (S : G.State C)

/-- Interchange on a closed collection of two-color components. -/
noncomputable def change {a b : Hue} {P : V → Prop} (cl : G.Closed S.f a b P) :
    G.State C where
  f := G.interchange S.f a b P
  hole := S.hole
  opt := S.opt
  proper := interchange_proper cl S.proper
  covers := fun e h => S.covers e (interchange_hole.mp h)

variable {S} {P : V → Prop}

theorem change_at (cl : G.Closed S.f a b P) (i : G.I x e) (h : P x) :
    (S.change cl).f e = (S.f e).map (swap a b) := interchange_in i h

theorem change_off (cl : G.Closed S.f a b P) (i : G.I x e) (h : ¬ P x) :
    (S.change cl).f e = S.f e := interchange_out cl i h

theorem change_miss (cl : G.Closed S.f a b P) (h : P x) (m : G.Missing S.f x c) :
    G.Missing (S.change cl).f x (swap a b c) := by
  intro d id he
  rw [change_at cl id h] at he
  apply m _ id
  simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap a b)) he

end State

namespace Runs

theorem closed (r : Runs R S.f (S.hole k) a) (t : Tri a b c) :
    G.Closed S.f b c R.On := by
  rintro x y hx ⟨e,j,he⟩
  have ne : S.f e ≠ some a := by
    rcases he with h | h <;> simp [h,t.1.symm,t.2.1.symm]
  exact (Ring.to_side r hx j ne).onR

theorem type_used (r : Runs R S.f (S.hole k) a) (on' : R.On x) : G.Uses S.f x a := by
  obtain ⟨i,rfl⟩ := on'
  exact ⟨_,(R.star i).r,r.spoke_color i⟩

theorem gap_side (r : Runs R S.f (S.hole k) a) (j : G.Join x (S.hole k) y) :
    R.Side x y := ⟨_,j,r.has⟩

theorem identify (r : Runs R S.f (S.hole k) a) (j : G.Join x (S.hole k) y)
    {d : Hue} (t : Tri d b c) (mx : G.Missing S.f x b)
    (my : G.Missing S.f y c) : a = d := by
  have h := r.gap_side j
  have ab : a ≠ b := fun eq => not_missing.mpr (r.type_used h.onL) (eq.symm ▸ mx)
  have ac : a ≠ c := fun eq => not_missing.mpr (r.type_used h.onR) (eq.symm ▸ my)
  exact (t.all a).resolve_right (fun h => h.elim ab ac)

theorem reverse (r : Runs R S.f (S.hole k) a) (t : Tri a b c) :
    Runs R (S.change (r.closed t)).f (S.hole k) a := by
  let cl := r.closed t
  refine ⟨r.has,(S.change cl).uncolored k,?_,?_,?_⟩
  · intro i h
    exact r.only i (interchange_hole.mp h)
  · intro i h
    rw [State.change_at cl (R.join i).left ⟨_,rfl⟩] at h
    apply r.avoid i
    simpa [Option.map_map,Function.comp_def,swap_fixed t.1 t.2.1] using
      congrArg (Option.map (swap b c)) h
  · intro i
    right
    rw [State.change_at cl (R.star i).r ⟨_,rfl⟩,r.spoke_color]
    simp [swap_fixed t.1 t.2.1]

theorem orders (r : Runs R S.f (S.hole k) a) (t : Tri a b c)
    (j : G.Join x (S.hole k) y) :
    (G.Missing S.f x b ∧ G.Missing S.f y c) ∨
    (G.Missing S.f x c ∧ G.Missing S.f y b) := by
  obtain ⟨u,mu⟩ := missing_at_hole j.left r.blank
  obtain ⟨v,mv⟩ := missing_at_hole j.right r.blank
  have s := r.gap_side j
  have ua : u ≠ a := fun h => not_missing.mpr (r.type_used s.onL) (h ▸ mu)
  have va : v ≠ a := fun h => not_missing.mpr (r.type_used s.onR) (h ▸ mv)
  have uv : u ≠ v := fun h => not_missing.mpr (S.other_uses r.blank j mu) (h.symm ▸ mv)
  have bu := (t.all u).resolve_left ua
  have bv := (t.all v).resolve_left va
  grind

end Runs

namespace Family
variable {A : Family S}

theorem Prepared.flipped (pt : A.Prepared T) (k : C) (t : Tri (A.hue k) b c) :
    ∃ U : G.State C, A.Prepared U ∧ U.hole = T.hole ∧
      (∀ x, (A.ring k).On x → ∀ e, G.I x e → U.f e = (T.f e).map (swap b c)) ∧
      ∀ e, ¬(A.ring k).Has e → U.f e = T.f e := by
  let r := pt.runs k
  let cl := r.closed t
  let H := T.change cl
  have on' : ∀ x, (A.ring k).On x → ∀ e, G.I x e → H.f e = (T.f e).map (swap b c) :=
    fun _ hx _ he => State.change_at cl he hx
  have off : ∀ e, ¬(A.ring k).Has e → H.f e = T.f e := by
    intro e he
    by_cases h : ∃ x, G.I x e ∧ (A.ring k).On x
    · obtain ⟨x,hx,ox⟩ := h
      obtain ⟨i,rfl⟩ := ox
      rw [on' _ ⟨i,rfl⟩ _ hx,(A.ring k).out_edge i hx he,r.spoke_color]
      simp [swap_fixed t.1 t.2.1]
    · exact if_neg h
  exact ⟨H,pt.advance k (r.reverse t) (fun _ _ => rfl) off,rfl,on',off⟩

theorem Prepared.orient (pt : A.Prepared T) (k : C) (t : Tri (A.hue k) b c)
    (j : G.Join x (T.hole k) y) :
    ∃ U : G.State C, A.Prepared U ∧ U.hole = T.hole ∧
      G.Missing U.f x b ∧ G.Missing U.f y c ∧ ∀ e, ¬(A.ring k).Has e → U.f e = T.f e := by
  rcases (pt.runs k).orders t j with ⟨mx,my⟩ | ⟨mx,my⟩
  · exact ⟨T,pt,rfl,mx,my,fun _ _ => rfl⟩
  obtain ⟨U,pu,holes,act,off⟩ := pt.flipped k t
  have side := (pt.runs k).gap_side j
  refine ⟨U,pu,holes,?_,?_,off⟩
  · intro e ie he
    rw [act _ side.onL _ ie] at he
    apply mx _ ie
    simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap b c)) he
  · intro e ie he
    rw [act _ side.onR _ ie] at he
    apply my _ ie
    simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap b c)) he

/-- Control on incidence colors and hole labels away from cycle k. -/
structure Away (A : Family S) (k : C) (T U : G.State C) : Prop where
  hole : ∀ l, l ≠ k → U.hole l = T.hole l
  edge : ∀ e, ¬(A.ring k).Has e → U.f e = T.f e

theorem Away.localEq (h : A.Away k T U) (ne : l ≠ k) (ox : (A.ring l).On x)
    (i : G.I x e) : U.f e = T.f e :=
  h.edge _ (fun used => ne (A.owner ox ((A.ring k).has_on used i)))

theorem Away.missing (h : A.Away k T U) (ne : l ≠ k) (ox : (A.ring l).On x)
    (m : G.Missing T.f x a) : G.Missing U.f x a := by
  intro e ie
  rw [h.localEq ne ox ie]
  exact m e ie

theorem Prepared.at_edge (pt : A.Prepared T) (k : C)
    (h : (A.ring k).Side x y) (t : Tri (A.hue k) b c) :
    ∃ U : G.State C, A.Prepared U ∧ G.Join x (U.hole k) y ∧
      G.Missing U.f x b ∧ G.Missing U.f y c ∧ A.Away k T U := by
  obtain ⟨e,j,⟨i,ie⟩⟩ := h
  obtain ⟨W,pw,gap,other,same⟩ := pt.rotate k i
  have jw : G.Join x (W.hole k) y := by rw [gap,ie]; exact j
  obtain ⟨U,pu,eq,mx,my,off⟩ := pw.orient k t jw
  refine ⟨U,pu,by rw [eq]; exact jw,mx,my,?_,?_⟩
  · rw [eq]
    exact other
  · exact fun d hd => (off d hd).trans (same d hd)

theorem Prepared.at_position (pt : A.Prepared T) (k : C)
    (h : (A.ring k).On x) (ab : A.hue k ≠ b) :
    ∃ U : G.State C, A.Prepared U ∧ G.I x (U.hole k) ∧
      G.Missing U.f x b ∧ A.Away k T U := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨U,pu,j,mx,_,off⟩ := pt.at_edge k ((A.ring k).side i) (complete ab)
  exact ⟨U,pu,j.left,mx,off⟩

#print axioms Prepared.at_edge
end Family
end Network.Net
end

/- 12. Network/Exchange.lean -/
section
/-! Swaps on one edge or on a path of two edges. Two disjoint
two-color components that would free the same color at opposite ends
of a defect cannot exist. -/
namespace Network.Net
open Hue

variable {V E C : Type} {G : Net V E} {S T U : G.State C} {f g : Paint E}
  {x y z u v : V} {e d : E} {a b c : Hue} {P Q : V → Prop}

theorem Missing.transport (m : G.Missing f x a) (eq : ∀ e, G.I x e → g e = f e) :
    G.Missing g x a := fun e i h => m _ i ((eq e i).symm.trans h)

theorem Closed.transport (cl : G.Closed f a b P)
    (eq : ∀ x, P x → ∀ e, G.I x e → g e = f e) : G.Closed g a b P := by
  rintro x y px ⟨e,j,h⟩
  rw [eq x px e j.left] at h
  exact cl px ⟨_,j,h⟩

theorem Closed.flip (cl : G.Closed f a b P) : G.Closed f b a P := by
  rintro x y px ⟨e,j,h⟩
  exact cl px ⟨_,j,Or.symm h⟩

theorem Step.one (s : G.Step f a b x z) (pf : G.Proper f)
    (j : G.Join x e y) (he : f e = some a) (m : G.Missing f x b) : z = y :=
  Tip.unique (.inr m) pf s ⟨_,j,.inl he⟩

theorem Step.two (s : G.Step f a b x z) (pf : G.Proper f)
    (j : G.Join x e y) (he : f e = some a)
    (k : G.Join x d u) (hd : f d = some b) : z = y ∨ z = u := by
  obtain ⟨w,jw,h⟩ := s
  rcases h with hw | hw
  · have ew := pf j.left jw.left he hw
    subst w
    exact .inl (j.unique jw)
  · have dw := pf k.left jw.left hd hw
    subst w
    exact .inr (k.unique jw)

theorem Closed.edge (pf : G.Proper f) (j : G.Join x e y) (he : f e = some a)
    (mx : G.Missing f x b) (my : G.Missing f y b) :
    G.Closed f a b (fun v => v = x ∨ v = y) := by
  rintro v z (rfl | rfl) s
  · exact .inr (s.one pf j he mx)
  · exact .inl (s.one pf j.rev he my)

theorem Closed.pair (pf : G.Proper f) (j : G.Join x e z) (k : G.Join z d y)
    (he : f e = some a) (hd : f d = some b)
    (mx : G.Missing f x b) (my : G.Missing f y a) :
    G.Closed f a b (fun v => v = x ∨ v = z ∨ v = y) := by
  rintro v w (rfl | rfl | rfl) s
  · exact .inr (.inl (s.one pf j he mx))
  · exact (s.two pf j.rev he k hd).elim Or.inl (fun h => .inr (.inr h))
  · have s' : G.Step f b a v w := by
      obtain ⟨l,u,h⟩ := s
      exact ⟨_,u,Or.symm h⟩
    exact .inr (.inl (s'.one pf k.rev hd my))

theorem Leaf.miss (l : G.Leaf x) (i : G.I x e) (h : f e = some a) (ab : a ≠ b) :
    G.Missing f x b := by
  intro d id
  rw [l d e id i,h]
  simp [ab]

theorem State.two_changes (S : G.State C) {k : C}
    (j : G.Join x (S.hole k) y) (mx : G.Missing S.f x b) (my : G.Missing S.f y c)
    (first : G.Closed S.f a b P) (second : G.Closed S.f a c Q)
    (px : P x) (qy : Q y) (sep : ∀ t, P t → Q t → False) : False := by
  let T := S.change first
  have eq : ∀ t, Q t → ∀ w, G.I t w → T.f w = S.f w :=
    fun t qt _ i => State.change_off first i (fun pt => sep t pt qt)
  have cl : G.Closed T.f a c Q := second.transport eq
  have my' : G.Missing T.f y c := my.transport (eq _ qy)
  have mx' : G.Missing T.f x a := by simpa using State.change_miss first px mx
  let U := T.change cl
  have x' : G.Missing U.f x a :=
    mx'.transport (fun _ i => State.change_off cl i (sep x px))
  have y' : G.Missing U.f y a := by simpa [U] using State.change_miss cl qy my'
  apply U.no_fill (U.uncolored k) a
  intro t i
  rcases j.all i with rfl | rfl <;> assumption

namespace Family
variable (A : Family S) (I : C → Prop)

/-- The change from T to U is confined to rings indexed by I. -/
structure Local (T U : G.State C) : Prop where
  hole : ∀ k, ¬I k → U.hole k = T.hole k
  atVertex : ∀ x, (∀ k, I k → ¬(A.ring k).On x) → ∀ e, G.I x e → U.f e = T.f e

/-- A supporting path confines all of its vertices to the starting
point, its exterior spoke end, and positions on the indicated rings. -/
def Zone (k : C) (x : V) (t : V) :=
  t = x ∨ (A.Outside t ∧ (A.ring k).Arm x t) ∨ ∃ l, I l ∧ (A.ring l).On t

/-- Prepare just the supporting rings. The hole at x will be arranged
on the original ring separately. -/
def Offer (k : C) (x : V) (b : Hue) :=
  ¬ I k ∧ ∃ P : V → Prop, P x ∧ (∀ t, P t → A.Zone I k x t) ∧
    ∀ T : G.State C, A.Prepared T → ∃ U : G.State C,
      A.Prepared U ∧ A.Local I T U ∧
      (G.Missing U.f x b → G.Closed U.f (A.hue k) b P)

variable {A I} {k l : C} {J : C → Prop}

theorem Away.single (h : A.Away l T U) : A.Local (fun d => d = l) T U := by
  refine ⟨h.hole,?_⟩
  intro x out e i
  exact h.edge e (fun he => out l rfl ((A.ring l).has_on he i))

theorem Local.same (h : A.Local I T U) (x : V) (on' : (A.ring k).On x) (nk : ¬I k) :
    ∀ e, G.I x e → U.f e = T.f e := by
  apply h.atVertex x
  intro d id od
  exact nk (A.owner od on' ▸ id)

theorem Zone.avoids (h : A.Zone I k x z) (on' : (A.ring k).On x)
    (ne : ¬ J k) (dis : ∀ d, I d → J d → False) :
    ∀ d, J d → ¬(A.ring d).On z := by
  intro d jd od
  rcases h with rfl | ⟨out,_⟩ | ⟨l,il,ol⟩
  · exact ne (A.owner od on' ▸ jd)
  · exact out _ od
  · exact dis l il (A.owner od ol ▸ jd)

theorem Zone.sep (h : A.Zone I k x z) (g : A.Zone J k y z) (side : (A.ring k).Side x y)
    (ni : ¬I k) (nj : ¬J k) (dis : ∀ d, I d → J d → False) : False := by
  have left := h.avoids side.onL nj dis
  have right := g.avoids side.onR ni (fun d j i => dis d i j)
  rcases h with rfl | ⟨ox,hx⟩ | ⟨d,id,od⟩
  · rcases g with eq | ⟨out,_⟩ | ⟨d,jd,od⟩
    · exact side.ne eq
    · exact out _ side.onL
    · exact left d jd od
  · rcases g with rfl | ⟨_,hy⟩ | ⟨d,jd,od⟩
    · exact ox _ side.onR
    · exact side.ne (A.unique_source hx hy)
    · exact left d jd od
  · exact right d id od

theorem Offer.incompatible (o : A.Offer I k x b) (p : A.Offer J k y c)
    (side : (A.ring k).Side x y) (t : Tri (A.hue k) b c)
    (dis : ∀ d, I d → J d → False) : False := by
  obtain ⟨ni,P,px,pz,prepare⟩ := o
  obtain ⟨nj,Q,qy,qz,prep⟩ := p
  obtain ⟨B,pb,j,mx,my,_⟩ := A.initial.at_edge k side t
  obtain ⟨T,pt,lt,first⟩ := prepare B pb
  obtain ⟨U,_,lu,second⟩ := prep T pt
  have mx' : G.Missing T.f x b := mx.transport (lt.same x side.onL ni)
  have my' : G.Missing T.f y c := my.transport (lt.same y side.onR ni)
  have mx'' : G.Missing U.f x b := mx'.transport (lu.same x side.onL nj)
  have my'' : G.Missing U.f y c := my'.transport (lu.same y side.onR nj)
  have ju : G.Join x (U.hole k) y := by rw [lu.hole k nj,lt.hole k ni]; exact j
  have cl : G.Closed U.f (A.hue k) b P := (first mx').transport
    (fun z h => lu.atVertex z ((pz z h).avoids side.onL nj dis))
  exact U.two_changes ju mx'' my'' cl (second my'') px qy
    (fun z h g => (pz z h).sep (qz z g) side ni nj dis)

end Family
end Network.Net
end

/- 13. Network/Adjacent.lean -/
section
/-! The one-step spacing rules, expressed at actual graph vertices. -/
namespace Network.Net.Family
open Hue

variable {V E C : Type} {G : Net V E} {S T : G.State C} (A : Family S)

def Mark (k : C) (x : V) := ∃ z, (A.ring k).Arm x z ∧ G.Leaf z
def Direct (k : C) (x : V) (l : C) :=
  k ≠ l ∧ ∃ z, (A.ring k).Arm x z ∧ (A.ring l).On z
def Shared (k : C) (x : V) (l : C) :=
  ∃ z y, (A.ring k).Arm x z ∧ (A.ring l).Arm y z ∧ x ≠ y

variable {A} {k l m : C} {x y z u v : V} {a b c : Hue} {e : E}

theorem Direct.hue (d : A.Direct k x l) : A.hue k = A.hue l := by
  obtain ⟨_,_,h,o⟩ := d
  exact A.same_type h o

theorem Shared.hue (d : A.Shared k x l) : A.hue k ≠ A.hue l := by
  obtain ⟨_,_,h,g,n⟩ := d
  exact A.diff_type h g n

theorem Shared.diff (d : A.Shared k x l) : k ≠ l :=
  fun eq => d.hue (congrArg A.hue eq)

theorem Mark.not_direct (m : A.Mark k x) (d : A.Direct k x l) : False := by
  obtain ⟨z,h,leaf⟩ := m
  obtain ⟨_,w,g,o⟩ := d
  exact A.leaf_out leaf _ (h.unique g ▸ o)

theorem Shared.not_direct (s : A.Shared k x l) (d : A.Direct k x m) : False := by
  obtain ⟨z,y,h,g,ne⟩ := s
  obtain ⟨_,w,j,o⟩ := d
  exact A.shared_out h g ne _ (h.unique j ▸ o)

theorem Shared.not_mark (s : A.Shared k x l) (d : A.Mark k x) : False := by
  obtain ⟨z,y,h,g,ne⟩ := s
  obtain ⟨w,j,leaf⟩ := d
  have lz : G.Leaf z := (h.unique j).symm ▸ leaf
  obtain ⟨e,p⟩ := h.adj
  obtain ⟨f,q⟩ := g.adj
  have eq := lz _ _ p.right q.right
  subst f
  exact ne (q.rev.unique p.rev)

theorem Direct.unique (d : A.Direct k x l) (d' : A.Direct k x m) : l = m := by
  obtain ⟨_,_,h,ol⟩ := d
  obtain ⟨_,_,g,om⟩ := d'
  exact A.owner ol ((h.unique g).symm ▸ om)

theorem Mark.offer (d : A.Mark k x) (h : A.hue k ≠ b) :
    A.Offer (fun _ => False) k x b := by
  obtain ⟨z,arm,leaf⟩ := d
  obtain ⟨e,j⟩ := arm.adj
  refine ⟨id,fun v => v = x ∨ v = z,.inl rfl,?_,?_⟩
  · rintro t (rfl | rfl)
    · exact .inl rfl
    · exact .inr (.inl ⟨A.leaf_out leaf,arm⟩)
  · intro T pt
    refine ⟨T,pt,⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩,?_⟩
    intro mx
    have he := arm.hue (pt.runs k) j
    exact Closed.edge T.proper j he mx (leaf.miss j.right he h)

theorem Direct.offer (d : A.Direct k x l) (h : A.hue k ≠ b) :
    A.Offer (fun t => t = l) k x b := by
  have lb : A.hue l ≠ b := d.hue ▸ h
  obtain ⟨ne,z,arm,on'⟩ := d
  obtain ⟨e,j⟩ := arm.adj
  refine ⟨ne,fun v => v = x ∨ v = z,.inl rfl,?_,?_⟩
  · rintro t (rfl | rfl)
    · exact .inl rfl
    · exact .inr (.inr ⟨l,rfl,on'⟩)
  · intro T pt
    obtain ⟨U,pu,_,mz,away⟩ := pt.at_position l on' lb
    exact ⟨U,pu,away.single,
      fun mx => Closed.edge U.proper j (arm.hue (pu.runs k) j) mx mz⟩

theorem Shared.offer (d : A.Shared k x l) :
    A.Offer (fun t => t = l) k x (A.hue l) := by
  have ne := d.diff
  have diff := d.hue
  obtain ⟨z,y,h,g,xy⟩ := d
  obtain ⟨e,j⟩ := h.adj
  obtain ⟨f,j'⟩ := g.adj
  refine ⟨ne,fun v => v = x ∨ v = z ∨ v = y,.inl rfl,?_,?_⟩
  · rintro t (rfl | rfl | rfl)
    · exact .inl rfl
    · exact .inr (.inl ⟨A.shared_out h g xy,h⟩)
    · exact .inr (.inr ⟨l,rfl,g.1⟩)
  · intro T pt
    obtain ⟨U,pu,_,my,away⟩ := pt.at_position l g.1 diff.symm
    exact ⟨U,pu,away.single,fun mx =>
      Closed.pair U.proper j j'.rev (h.hue (pu.runs k) j) (g.hue (pu.runs l) j') mx my⟩

theorem another (a : Hue) : ∃ b, a ≠ b := by
  cases a
  · exact ⟨Y,by decide⟩
  · exact ⟨Z,by decide⟩
  · exact ⟨X,by decide⟩

theorem Mark.no_mark (m : A.Mark k x) (s : (A.ring k).Side x y)
    (d : A.Mark k y) : False := by
  obtain ⟨b,hb⟩ := another (A.hue k)
  exact (m.offer hb).incompatible (d.offer (complete hb).2.1) s (complete hb) (fun _ h => h.elim)

theorem Mark.no_direct (m : A.Mark k x) (s : (A.ring k).Side x y)
    (d : A.Direct k y l) : False := by
  obtain ⟨b,hb⟩ := another (A.hue k)
  exact (m.offer hb).incompatible (d.offer (complete hb).2.1) s (complete hb) (fun _ h => h.elim)

theorem Mark.no_shared (p : A.Mark k x) (s : (A.ring k).Side x y)
    (q : A.Shared k y l) : False :=
  q.offer.incompatible (p.offer (complete q.hue).2.1) s.rev (complete q.hue) (fun _ _ h => h)

theorem Direct.no_shared (p : A.Direct k x m) (s : (A.ring k).Side x y)
    (q : A.Shared k y l) : False := by
  apply q.offer.incompatible (p.offer (complete q.hue).2.1) s.rev (complete q.hue)
  rintro _ rfl rfl
  exact q.hue p.hue

theorem Direct.same_adj (p : A.Direct k x l) (s : (A.ring k).Side x y)
    (q : A.Direct k y m) : l = m := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨b,hb⟩ := another (A.hue k)
  exact (p.offer hb).incompatible (q.offer (complete hb).2.1) s (complete hb)
    (fun _ i j => ne (i.symm.trans j))

theorem Shared.same_adj (p : A.Shared k x l) (s : (A.ring k).Side x y)
    (q : A.Shared k y m) : A.hue l = A.hue m := by
  apply Classical.byContradiction
  intro ne
  exact p.offer.incompatible q.offer s ⟨p.hue,q.hue,ne⟩
    (fun _ i j => ne (congrArg A.hue (i.symm.trans j)))

/-- A pair of links joining two adjacent pairs permits both changes
simultaneously, since the second hole can be prepared along its edge. -/
theorem no_square (ne : k ≠ l) (p : (A.ring k).Arm x u) (q : (A.ring k).Arm y v)
    (s : (A.ring k).Side x y) (t : (A.ring l).Side u v) : False := by
  obtain ⟨b,hb⟩ := another (A.hue k)
  have tr := complete hb
  have eq := A.same_type p t.onL
  obtain ⟨B,pb,j,mx,my,_⟩ := A.initial.at_edge k s tr
  obtain ⟨D,pd,_,mu,mv,away⟩ := pb.at_edge l t
    (show Tri (A.hue l) b (third (A.hue k) b) by rw [←eq]; exact tr)
  obtain ⟨d,jd⟩ := p.adj
  obtain ⟨w,jw⟩ := q.adj
  have first := Closed.edge D.proper jd (p.hue (pd.runs k) jd) (away.missing ne s.onL mx) mu
  have next := Closed.edge D.proper jw (q.hue (pd.runs k) jw) (away.missing ne s.onR my) mv
  have j' : G.Join x (D.hole k) y := by rw [away.hole k ne]; exact j
  apply D.two_changes j' (away.missing ne s.onL mx) (away.missing ne s.onR my)
    first next (.inl rfl) (.inl rfl)
  rintro z (rfl | rfl) (h | h)
  · exact s.ne h
  · exact ne (A.owner s.onL (h.symm ▸ t.onR))
  · exact ne (A.owner s.onR (h ▸ t.onL))
  · exact t.ne h

#print axioms no_square
#print axioms Shared.same_adj
end Network.Net.Family
end

/- 14. Network/Change.lean -/
section
/-! Local description of the new ring after changing one spoke.
The two missing colors at the retained hole determine its new type. -/
namespace Network.Net

open Hue
variable {V E C : Type} {G : Net V E} {S T U : G.State C}
    {k l m : C} {x y z u v : V} {e d : E} {a b c : Hue} {P : V → Prop}

namespace Ring

theorem Side.neighbor {R : G.Ring} (_h : R.Side x y) (u : V)
    (different : x ≠ u) (r : Runs R S.f (S.hole k) a)
    (j : G.Join x (S.hole k) y) (t : Tri a b c)
    (miss : G.Missing S.f y c) (s : R.Side y u) (w : G.Join y e u) :
    S.f e = some b := by
  have neq : e ≠ S.hole k := by
    intro he
    subst e
    exact different (w.unique j.rev)
  obtain ⟨g,hg,ga⟩ := s.colored r w neq
  have gc : g ≠ c := fun eq => miss e w.left (eq ▸ hg)
  have gb := ((t.all g).resolve_left ga).resolve_right gc
  exact hg.trans (congrArg some gb)

end Ring
namespace Family

variable (A : Family S) (B : Family U)

def Stable (k : C) := B.ring k = A.ring k ∧ B.hue k = A.hue k

/-- Keep every old ring whose defining data remain valid. -/
theorem retain (U : G.State C) :
    ∃ B : Family U, ∀ k, Runs (A.ring k) U.f (U.hole k) (A.hue k) → A.Stable B k := by
  classical
  have pick : ∀ k, ∃ R a, Runs R U.f (U.hole k) a ∧
      (Runs (A.ring k) U.f (U.hole k) (A.hue k) → R = A.ring k ∧ a = A.hue k) := by
    intro k
    by_cases h : Runs (A.ring k) U.f (U.hole k) (A.hue k)
    · exact ⟨_,_,h,fun _ => ⟨rfl,rfl⟩⟩
    · obtain ⟨R,a,r⟩ := U.ring k
      exact ⟨R,a,r,fun hh => False.elim (h hh)⟩
  let R := fun k => Classical.choose (pick k)
  have ty := fun k => Classical.choose_spec (pick k)
  let h := fun k => Classical.choose (ty k)
  have pair := fun k => Classical.choose_spec (ty k)
  exact ⟨⟨R,h,fun k => (pair k).1⟩,fun k => (pair k).2⟩

structure Turn (k : C) (x y : V) (b : Hue) : Prop where
  hue : B.hue k = b
  side : (B.ring k).Side x y
  arm : ∀ z, (A.ring k).Arm x z → (B.ring k).Arm x z
  next : ∀ u, (A.ring k).Side x u → (B.ring k).Side x u
  across : ∀ v, (A.ring k).Arm y v → (B.ring k).Side y v
  bend : ∀ u, x ≠ u → (A.ring k).Side y u → (B.ring k).Arm y u

variable {A B}

theorem Prepared.changed (pt : A.Prepared T) (cl : G.Closed T.f a b P) :
    ∃ B : Family (T.change cl), ∀ l, (∀ x, (A.ring l).On x → ¬P x) → A.Stable B l := by
  obtain ⟨B,h⟩ := A.retain (T.change cl)
  refine ⟨B,?_⟩
  intro l alone
  apply h
  apply (pt.runs l).keep
  · intro j
    exact State.change_off cl ((A.ring l).join j).left (alone _ ⟨_,rfl⟩)
  · intro j
    exact .inr (State.change_off cl ((A.ring l).star j).r (alone _ ⟨_,rfl⟩))

theorem Prepared.turn (pt : A.Prepared T) (k : C) (t : Tri (A.hue k) b c)
    (j : G.Join x (T.hole k) y) (mx : G.Missing T.f x b) (my : G.Missing T.f y c)
    (cl : G.Closed T.f (A.hue k) b P) (px : P x) (ny : ¬P y)
    (B : Family (T.change cl)) : A.Turn B k x y b := by
  let U := T.change cl
  have ju : G.Join x (U.hole k) y := j
  have new := B.runs k
  have side := new.gap_side ju
  have old := pt.runs k
  have s := old.gap_side j
  have x' : G.Missing U.f x (A.hue k) := by simpa [U] using State.change_miss cl px mx
  have y' : G.Missing U.f y c := my.transport (fun _ i => State.change_off cl i ny)
  have hue : B.hue k = b := new.identify ju t.rotate.flip x' y'
  refine ⟨hue,side,?_,?_,?_,?_⟩
  · intro z arm
    obtain ⟨e,je⟩ := arm.adj
    apply Ring.from_color new side.onL je
    rw [State.change_at cl je.left px,arm.hue old je,hue]
    simp
  · intro u s'
    obtain ⟨e,je,he'⟩ := s'
    apply Ring.to_side new side.onL je
    intro he
    have off := (show (A.ring k).Side x u from
      ⟨e,je,he'⟩).avoid old je
    have h : U.f e = some (B.hue k) := he
    unfold U at h
    rw [State.change_at cl je.left px,hue] at h
    apply off
    simpa [Option.map_map,Function.comp_def] using congrArg (Option.map (swap (A.hue k) b)) h
  · intro v g
    obtain ⟨e,je⟩ := g.adj
    apply Ring.to_side new side.onR je
    rw [State.change_off cl je.left ny,g.hue old je,hue]
    simp [t.1]
  · intro u ne g
    obtain ⟨e,je,he'⟩ := g
    have h := s.neighbor u ne old j t my
      (show (A.ring k).Side y u from ⟨e,je,he'⟩) je
    apply Ring.from_color new side.onR je
    rw [State.change_off cl je.left ny,h,hue]

/-- Only the designated color changes at an independently prepared
endpoint. This also applies to the far end of a two-spoke interchange. -/
theorem Prepared.new_hue (pt : A.Prepared T) (k : C)
    (cl : G.Closed T.f a b P) (B : Family (T.change cl))
    (ab : a ≠ b) (col : A.hue k = a ∨ A.hue k = b)
    (i : G.I x (T.hole k)) (px : P x)
    (miss : G.Missing T.f x (swap a b (A.hue k))) :
    B.hue k = swap a b (A.hue k) := by
  obtain ⟨y,j⟩ := G.other i
  let t := A.hue k
  let u := swap a b t
  have ne : t ≠ u := by
    change A.hue k ≠ swap a b (A.hue k)
    rcases col with h | h <;> rw [h] <;> simp [ab,ab.symm]
  let w := third t u
  have tri : Tri t u w := complete ne
  have my : G.Missing T.f y w := by
    rcases (pt.runs k).orders tri j with h | h
    · exact h.2
    · exact False.elim (not_missing.mpr (T.other_uses (T.uncolored k) j miss) h.2)
  have wa : w ≠ a := by
    have h1 := tri.2.1
    have h2 := tri.2.2
    unfold u at h2
    unfold t at h1 h2
    rcases col with h | h <;> simp only [h,swap_left,swap_right] at h1 h2 <;> grind
  have wb : w ≠ b := by
    have h1 := tri.2.1
    have h2 := tri.2.2
    unfold u at h2
    unfold t at h1 h2
    rcases col with h | h <;> simp only [h,swap_left,swap_right] at h1 h2 <;> grind
  have my' : G.Missing (T.change cl).f y w := by
    by_cases py : P y
    · simpa [swap_fixed wa wb] using State.change_miss cl py my
    · exact my.transport (fun _ i => State.change_off cl i py)
  have mx' : G.Missing (T.change cl).f x t := by
    simpa [t] using State.change_miss cl px miss
  exact (B.runs k).identify j tri.rotate.flip mx' my'

end Family
end Network.Net
end

/- 15. Network/Switch.lean -/
section
/-! Three ways to carry out a turn, retaining nonparticipating rings. -/
namespace Network.Net

/-- All existing leaf edges retain their colors. Inactive labels do
not count. We orient the equality from the new coloring to the old. -/
def Pinned {V E : Type} (G : Net V E) (f g : Paint E) : Prop :=
  ∀ ⦃v e⦄, G.I v e → G.Leaf v → g e = f e

theorem Pinned.refl {V E : Type} (G : Net V E) (f : Paint E) : G.Pinned f f :=
  fun _ _ _ _ => rfl

theorem Pinned.trans {V E : Type} {G : Net V E} {f g h : Paint E}
    (p : G.Pinned f g) (q : G.Pinned g h) : G.Pinned f h :=
  fun _ _ i l => (q i l).trans (p i l)

theorem Join.middle {V E : Type} {G : Net V E} {x y z : V} {e d : E}
    (j : G.Join x e z) (k : G.Join y d z) (diff : x ≠ y) : ¬G.Leaf z := by
  intro leaf
  obtain rfl := leaf _ _ j.right k.right
  exact diff (k.rev.unique j.rev)

namespace Family

open Hue
variable {V E C : Type} {G : Net V E} {S T U : G.State C}
    {A : Family S} {k l m : C} {x y z u v : V} {a b c : Hue}

theorem Prepared.pinned (p : A.Prepared T) : G.Pinned S.f T.f := by
  intro w e i leaf
  exact p.external e (fun k h => (A.ring k).on_not_leaf ((A.ring k).has_on h i) leaf)

theorem Prepared.pin_change (p : A.Prepared T) {P : V → Prop}
    (cl : G.Closed T.f a b P) (safe : ∀ v, P v → ¬G.Leaf v) :
    G.Pinned S.f (T.change cl).f := by
  intro w e i leaf
  exact (State.change_off cl i (fun h => safe w h leaf)).trans (p.pinned i leaf)

/-- Data used to contract a triangle after changing one of its spokes. -/
structure AtSpoke (A : Family S) (U : G.State C) (k : C) (x y : V) : Prop where
  pin : G.Pinned S.f U.f
  hole : G.Join x (U.hole k) y
  other : ∀ p q e, p ≠ x → (A.ring k).Arm p q → G.Join p e q → U.f e = some (A.hue k)

theorem Mark.turn (h : A.Mark k x) (side : (A.ring k).Side x y) (ne : A.hue k ≠ b) :
    ∃ (U : G.State C) (B : Family U), A.Turn B k x y b ∧ B.Mark k x ∧
      (∀ m, m ≠ k → A.Stable B m) ∧
      ∀ p q e, p ≠ x → (A.ring k).Arm p q → G.Join p e q → U.f e = some (A.hue k) := by
  obtain ⟨z,arm,leaf⟩ := h
  obtain ⟨e,j⟩ := arm.adj
  obtain ⟨T,pt,gap,mx,my,_⟩ := A.initial.at_edge k side (complete ne)
  have old := arm.hue (pt.runs k) j
  have cl := Closed.edge T.proper j old mx (leaf.miss j.right old ne)
  obtain ⟨B,fixed⟩ := pt.changed cl
  have yz : y ≠ z := fun h => side.onR.elim (fun i hi =>
    (A.ring k).on_not_leaf ⟨i,hi.trans h⟩ leaf)
  have turn := pt.turn k (complete ne) gap mx my cl (.inl rfl)
    (fun h => h.elim side.ne.symm yz) B
  refine ⟨_,B,turn,⟨z,turn.arm z arm,leaf⟩,?_,?_⟩
  · intro m hm
    apply fixed
    rintro p hp (rfl | rfl)
    · exact hm (A.owner hp side.onL)
    · exact (A.ring m).on_not_leaf hp leaf
  · intro p q d nx h j'
    have nz : p ≠ z := fun he => h.not_leaf (he.symm ▸ leaf)
    rw [State.change_off cl j'.left (fun h => h.elim nx nz)]
    exact h.hue (pt.runs k) j'

theorem Direct.turn (h : A.Direct k x l) (side : (A.ring k).Side x y) (ne : A.hue k ≠ b) :
    ∃ (U : G.State C) (B : Family U), A.Turn B k x y b ∧ B.Direct k x l ∧
      B.hue l = b ∧ A.AtSpoke U k x y ∧ ∀ m, m ≠ k → m ≠ l → A.Stable B m := by
  have hue := h.hue
  obtain ⟨kl,z,arm,on'⟩ := h
  obtain ⟨e,j⟩ := arm.adj
  obtain ⟨W,pw,g,mx,my,_⟩ := A.initial.at_edge k side (complete ne)
  obtain ⟨T,pt,iz,mz,away⟩ := pw.at_position l on' (show A.hue l ≠ b by rw [←hue]; exact ne)
  have gap : G.Join x (T.hole k) y := by rw [away.hole k kl]; exact g
  have mx' := away.missing kl side.onL mx
  have my' := away.missing kl side.onR my
  have cl := Closed.edge T.proper j (arm.hue (pt.runs k) j) mx' mz
  obtain ⟨B,fixed⟩ := pt.changed cl
  have yz : y ≠ z := fun eq => kl (A.owner side.onR (eq.symm ▸ on'))
  have turn := pt.turn k (complete ne) gap mx' my' cl (.inl rfl)
    (fun h => h.elim side.ne.symm yz) B
  have onB : (B.ring l).On z := (B.ring l).has_on (B.runs l).has iz
  have dB : B.Direct k x l := ⟨kl,z,turn.arm _ arm,onB⟩
  refine ⟨_,B,turn,dB,dB.hue.symm.trans turn.hue,⟨?_,gap,?_⟩,?_⟩
  · apply pt.pin_change
    rintro _ (rfl|rfl)
    · exact arm.not_leaf
    · exact (A.ring l).on_not_leaf on'
  · intro p q d nx a j'
    have nz : p ≠ z := fun eq => kl (A.owner a.1 (eq.symm ▸ on'))
    rw [State.change_off cl j'.left (fun h => h.elim nx nz)]
    exact a.hue (pt.runs k) j'
  intro m mk ml
  apply fixed
  rintro p hp (rfl | rfl)
  · exact mk (A.owner hp side.onL)
  · exact ml (A.owner hp on')

theorem Shared.turn (h : A.Shared k x l) (side : (A.ring k).Side x y) :
    ∃ (U : G.State C) (B : Family U), A.Turn B k x y (A.hue l) ∧
      B.hue l = A.hue k ∧ A.AtSpoke U k x y ∧ ∀ m, m ≠ k → m ≠ l → A.Stable B m := by
  have ne := h.hue
  have kl := h.diff
  obtain ⟨z,u,arm,g,xu⟩ := h
  have oz := A.shared_out arm g xu
  obtain ⟨e,j⟩ := arm.adj
  obtain ⟨d,j'⟩ := g.adj
  obtain ⟨W,pw,gap',mx,my,_⟩ := A.initial.at_edge k side (complete ne)
  obtain ⟨T,pt,iu,mu,away⟩ := pw.at_position l g.1 ne.symm
  have gap : G.Join x (T.hole k) y := by rw [away.hole k kl]; exact gap'
  have mx' := away.missing kl side.onL mx
  have my' := away.missing kl side.onR my
  have cl := Closed.pair T.proper j j'.rev (arm.hue (pt.runs k) j)
    (g.hue (pt.runs l) j') mx' mu
  obtain ⟨B,fixed⟩ := pt.changed cl
  have yz : y ≠ z := fun eq => oz k (eq ▸ side.onR)
  have yu : y ≠ u := fun eq => kl (A.owner side.onR (eq.symm ▸ g.1))
  have turn := pt.turn k (complete ne) gap mx' my' cl (.inl rfl)
    (fun h => h.elim side.ne.symm (fun h' => h'.elim yz yu)) B
  have promote := pt.new_hue l cl B ne (.inr rfl) iu (.inr (.inr rfl)) (by simpa using mu)
  refine ⟨_,B,turn,by simpa using promote,⟨?_,gap,?_⟩,?_⟩
  · apply pt.pin_change
    rintro _ (rfl|rfl|rfl)
    · exact arm.not_leaf
    · exact j.middle j' xu
    · exact g.not_leaf
  · intro p q d nx a h'
    have nz : p ≠ z := fun eq => oz k (eq ▸ a.1)
    have nu : p ≠ u := fun eq => kl (A.owner a.1 (eq.symm ▸ g.1))
    rw [State.change_off cl h'.left (fun h => h.elim nx (fun t => t.elim nz nu))]
    exact a.hue (pt.runs k) h'
  intro m mk ml
  apply fixed
  rintro p hp (rfl | rfl | rfl)
  · exact mk (A.owner hp side.onL)
  · exact oz m hp
  · exact ml (A.owner hp g.1)

#print axioms Shared.turn
end Family
end Network.Net
end

/- 16. Network/Spacing.lean -/
section
/-! Two-step spacing and transfer. The proof here does not require
maximization of the ranks. -/
namespace Network.Net.Family

open Hue
variable {V E C : Type} {G : Net V E} {S T U : G.State C}
    {A : Family S} {B : Family U} {k l m : C} {x y z u v : V} {a b c : Hue} {e : E}

/-- The old arm from the unchanged target is enough to certify the new
shared center. The general incidence proof then puts it off every ring. -/
theorem Turn.creates_shared (h : A.Turn B k x y b) (s : (A.ring k).Side y z)
    (xz : x ≠ z) (d : A.Direct k z l) (f : A.Stable B l) : B.Shared k y l := by
  obtain ⟨kl,u,arm,on'⟩ := d
  have yu : y ≠ u := fun eq => kl (A.owner s.onL (eq.symm ▸ on'))
  have newArm : (B.ring l).Arm u z := by
    rw [f.1]
    exact A.other_arm arm on'
  exact ⟨z,u,h.bend z xz s,newArm,yu⟩

theorem Direct.same_two (p : A.Direct k x l) (s : (A.ring k).Apart x z)
    (q : A.Direct k z m) : l = m := by
  obtain ⟨b,hb⟩ := another (A.hue k)
  obtain ⟨xz,y,xy,yz⟩ := s
  obtain ⟨U,B,turn,p',_,_,fix⟩ := p.turn xy hb
  apply Classical.byContradiction
  intro ne
  exact p'.no_shared turn.side
    (turn.creates_shared yz xz q (fix m q.1.symm (Ne.symm ne)))

theorem Mark.two_direct (p : A.Mark k x) (s : (A.ring k).Apart x z)
    (q : A.Direct k z m) : False := by
  obtain ⟨b,hb⟩ := another (A.hue k)
  obtain ⟨xz,y,xy,yz⟩ := s
  obtain ⟨U,B,turn,p',fix,_⟩ := p.turn xy hb
  exact p'.no_shared turn.side
    (turn.creates_shared yz xz q (fix m q.1.symm))

theorem Mark.no_two (p : A.Mark k x) (s : (A.ring k).Apart x z)
    (q : A.Mark k z) : False := by
  obtain ⟨b,hb⟩ := another (A.hue k)
  let c := third (A.hue k) b
  have tri : Tri b (A.hue k) c := (complete hb).rotate.flip
  obtain ⟨xz,y,xy,yz⟩ := s
  obtain ⟨U,B,turn,p',fix,keep⟩ := p.turn xy hb
  have arm := turn.bend z xz yz
  obtain ⟨v,qv,leaf⟩ := q
  obtain ⟨e,j⟩ := qv.adj
  have he := keep z v e xz.symm qv j
  have outside : B.Outside z := by
    intro l on'
    by_cases eq : l = k
    · subst l
      have no : U.f e ≠ some (B.hue k) := by rw [turn.hue,he]; simp [hb]
      exact (B.ring k).on_not_leaf (Ring.to_side (B.runs k) on' j no).onR leaf
    · rw [(fix l eq).1] at on'
      exact eq (A.owner on' qv.1)
  have t : Tri (B.hue k) c (A.hue k) := by rw [turn.hue]; exact tri.flip
  obtain ⟨T,pt,gap,mx,my,_⟩ := B.initial.at_edge k turn.side t
  obtain ⟨w,mw,lf⟩ := p'
  obtain ⟨d,jd⟩ := mw.adj
  obtain ⟨g,jg⟩ := arm.adj
  have first := Closed.edge T.proper jd (mw.hue (pt.runs k) jd) mx
    (lf.miss jd.right (mw.hue (pt.runs k) jd) t.1)
  have free : ∀ l, ¬(B.ring l).Has e := fun l h =>
    outside l ((B.ring l).has_on h j.left)
  have col := (pt.external e free).trans he
  have second := Closed.pair T.proper jg j (arm.hue (pt.runs k) jg) col my
    (leaf.miss j.right col t.2.1.symm)
  have wz : w ≠ z := fun eq => arm.not_leaf
    (by
      have hz : G.Leaf z := eq ▸ lf
      have eg := hz e g j.left jg.right
      subst g
      have yv := j.unique jg.rev
      exact yv.symm ▸ leaf)
  have wv : w ≠ v := by
    intro eq
    subst v
    have ed := lf _ _ j.right jd.right
    subst e
    exact xz (j.rev.unique jd.rev)
  apply T.two_changes gap mx my first second (.inl rfl) (.inl rfl)
  rintro r (rfl | rfl) (h | h | h)
  · exact xy.ne h
  · exact xz h
  · exact mw.not_leaf (h.symm ▸ leaf)
  · exact arm.not_leaf (h ▸ lf)
  · exact wz h
  · exact wv h

/-- Consecutive contacts with distinct supporting cycles. The type
restriction in the paper follows from adjacency, but is unnecessary in
this implication. -/
theorem transfer {d p : V} (s : (A.ring k).Side x y)
    (xu : (A.ring k).Arm x u) (du : (A.ring l).Arm d u) (xd : x ≠ d)
    (q : A.Shared k y m) (lm : l ≠ m) (ap : (A.ring l).Apart d p) :
    ¬ A.Mark l p ∧ ∀ n, A.Direct l p n → n = m := by
  have kl := A.diff_cycle xu du xd
  obtain ⟨U,B,turn,_,_,fix⟩ := q.turn s.rev
  have keep := (fix l kl.symm lm).1
  have newlink : B.Direct l d k := by
    refine ⟨kl.symm,u,?_,(turn.across u xu).onR⟩
    rw [keep]
    exact du
  have ap' : (B.ring l).Apart d p := by rw [keep]; exact ap
  constructor
  · rintro ⟨z,h,hz⟩
    have marked : B.Mark l p := ⟨z,by rw [keep]; exact h,hz⟩
    exact marked.two_direct ap'.rev newlink
  · intro n direct
    have nk : n ≠ k := fun eq => A.diff_type xu du xd
      ((congrArg A.hue eq.symm).trans direct.hue.symm)
    apply Classical.byContradiction
    intro nm
    have fixed := (fix n nk nm).1
    obtain ⟨ln,z,h,hz⟩ := direct
    have old : B.Direct l p n :=
      ⟨ln,z,by rw [keep]; exact h,by rw [fixed]; exact hz⟩
    exact nk (old.same_two ap'.rev newlink)

#print axioms transfer
#print axioms Mark.no_two
end Network.Net.Family
end

/- 17. Network/Long.lean -/
section
/-! Prepare a color on a cycle edge while avoiding both endpoints of the
edge, then support a five-edge interchange between two other rings. -/
namespace Network.Net
open Hue

variable {V E C : Type} {G : Net V E} {f : Paint E} {S T : G.State C}
  {R : G.Ring} {A : Family S} {k : C} {P : V → Prop} {a b c : Hue}
  {x y u v z w : V} {e d i j h : E}

theorem Ring.far_arc (R : G.Ring) (big : 5 ≤ R.n) (p : R.Pos) :
    ¬ G.I (R.v p) (R.arc (R.next (R.next p))) ∧
    ¬ G.I (R.v (R.next p)) (R.arc (R.next (R.next p))) := by
  constructor
  · intro i
    have eq := (R.two_arcs i).resolve_left (R.nx2 p)
    exact R.nx3 big p ((congrArg R.next eq).trans (R.np _))
  · intro i
    have eq := (R.two_arcs i).resolve_left (R.next_ne (R.next p))
    exact R.nx2 p (eq.trans (R.pn _))

theorem Ring.Side.far (s : R.Side x y) (big : 5 ≤ R.n) :
    ∃ p, ¬G.I x (R.arc p) ∧ ¬G.I y (R.arc p) := by
  obtain ⟨p,h⟩ := s.locate
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨_,R.far_arc big p⟩
  · exact ⟨_,(R.far_arc big p).symm⟩

theorem Step.flip (s : G.Step f a b x y) : G.Step f b a x y := by
  obtain ⟨e,j,m⟩ := s
  exact ⟨_,j,Or.symm m⟩

def Six (u z x y w v p : V) := p = u ∨ p = z ∨ p = x ∨ p = y ∨ p = w ∨ p = v

theorem Closed.five (pf : G.Proper f) (uz : G.Join u i z) (zx : G.Join z d x)
    (xy : G.Join x e y) (yw : G.Join y h w) (wv : G.Join w j v)
    (ci : f i = some b) (cd : f d = some a) (ce : f e = some b)
    (ch : f h = some a) (cj : f j = some b)
    (mu : G.Missing f u a) (mv : G.Missing f v a) :
    G.Closed f a b (Six u z x y w v) := by
  intro p q hp s
  unfold Six at *
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inr (.inl (s.flip.one pf uz ci mu))
  · have hh := s.two pf zx cd uz.rev ci
    grind
  · have hh := s.two pf zx.rev cd xy ce
    grind
  · have hh := s.two pf yw ch xy.rev ce
    grind
  · have hh := s.two pf yw.rev ch wv cj
    grind
  · have hh := s.flip.one pf wv.rev cj mv
    grind

namespace Family

def Interacts (A : Family S) (k : C) := ∃ x l, A.Direct k x l ∨ A.Shared k x l

/-- An isolated triangular ring needs no length bound. -/
def Long (A : Family S) := ∀ k, A.Interacts k → 5 ≤ (A.ring k).n

theorem prepare_middle (big : 5 ≤ (A.ring k).n) (s : (A.ring k).Side x y)
    (j : G.Join x e y) (diff : A.hue k ≠ b) :
    ∃ T : G.State C, A.Prepared T ∧ T.f e = some b ∧
      ¬G.I x (T.hole k) ∧ ¬G.I y (T.hole k) := by
  obtain ⟨p,nx,ny⟩ := s.far big
  obtain ⟨T,pt,eq,_,_⟩ := A.initial.rotate k p
  have hx : ¬G.I x (T.hole k) := eq.symm ▸ nx
  have hy : ¬G.I y (T.hole k) := eq.symm ▸ ny
  have ne : e ≠ T.hole k := fun he => hx (he ▸ j.left)
  obtain ⟨c,col,ca⟩ := s.colored (pt.runs k) j ne
  by_cases he : c = b
  · exact ⟨T,pt,he ▸ col,hx,hy⟩
  · obtain ⟨U,pu,hole,act,_⟩ := pt.flipped k (show Tri (A.hue k) c b from ⟨ca.symm,diff,he⟩)
    refine ⟨U,pu,?_,by rw [hole]; exact hx,by rw [hole]; exact hy⟩
    rw [act x s.onL _ j.left,col]
    simp

theorem Prepared.unchanged_type (pt : A.Prepared T) (k : C)
    (cl : G.Closed T.f a b P) (B : Family (T.change cl))
    (outside : ∀ p, G.I p (T.hole k) → ¬ P p) : B.hue k = A.hue k := by
  obtain ⟨u,v,j⟩ := T.ends (T.uncolored k)
  obtain ⟨t,diff⟩ := another (A.hue k)
  have tri := complete diff
  have hu := fun e (i : G.I u e) => State.change_off cl i (outside u j.left)
  have hv := fun e (i : G.I v e) => State.change_off cl i (outside v j.right)
  rcases (pt.runs k).orders tri j with ⟨mu,mv⟩ | ⟨mu,mv⟩
  · exact (B.runs k).identify j tri (mu.transport hu) (mv.transport hv)
  · exact (B.runs k).identify j tri.flip (mu.transport hu) (mv.transport hv)

/-- Repeated lower color at two adjacent shared positions. If the two
supporting cycles differ, both can be promoted in one interchange. -/
theorem promote (long : A.Long) {l m : C} (ne : l ≠ m)
    (s : (A.ring k).Side x y) (p : A.Shared k x l) (q : A.Shared k y m) :
    ∃ (U : G.State C) (B : Family U), B.hue l = A.hue k ∧ B.hue m = A.hue k ∧
      G.Pinned S.f U.f ∧ ∀ d, d ≠ l → d ≠ m → B.hue d = A.hue d := by
  have big := long k ⟨x,l,.inr p⟩
  have col := p.same_adj s q
  have kl := p.diff
  have km := q.diff
  have ab := p.hue
  have am := q.hue
  obtain ⟨z,u,hx,hu,xu⟩ := p
  obtain ⟨w,v,hy,hv,yv⟩ := q
  obtain ⟨e,xy,member⟩ := s
  have ss : (A.ring k).Side x y := ⟨e,xy,member⟩
  obtain ⟨i,uz⟩ := hu.adj
  obtain ⟨d,xz⟩ := hx.adj
  obtain ⟨h,yw⟩ := hy.adj
  obtain ⟨j,vw⟩ := hv.adj
  obtain ⟨W,pw,middle,nx,ny⟩ := prepare_middle big ss xy ab
  obtain ⟨D,pd,iu,mu,lmove⟩ := pw.at_position l hu.1 ab.symm
  obtain ⟨T,pt,iv,mv,mmove⟩ := pd.at_position m hv.1 am.symm
  have iu' : G.I u (T.hole l) := by rw [mmove.hole l ne]; exact iu
  have mu' := mmove.missing ne hu.1 mu
  have ce : T.f e = some (A.hue l) :=
    (mmove.localEq km hx.1 xy.left).trans ((lmove.localEq kl hx.1 xy.left).trans middle)
  have cj : T.f j = some (A.hue l) :=
    (hv.hue (pt.runs m) vw).trans (congrArg some col.symm)
  have cl := Closed.five T.proper uz xz.rev xy yw vw.rev (hu.hue (pt.runs l) uz)
    (hx.hue (pt.runs k) xz) ce (hy.hue (pt.runs k) yw) cj mu' mv
  obtain ⟨B,stable⟩ := pt.changed cl
  have left := pt.new_hue l cl B ab (.inr rfl) iu' (.inl rfl) (by simpa using mu')
  have right := pt.new_hue m cl B ab (.inr col.symm) iv
    (show Six u z x y w v v by simp [Six]) (by rw [←col,swap_right]; exact mv)
  refine ⟨_,B,by simpa using left,by rw [right,←col,swap_right],?_,?_⟩
  · apply pt.pin_change
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact hu.not_leaf
    · exact xz.middle uz xu
    · exact hx.not_leaf
    · exact hy.not_leaf
    · exact yw.middle vw yv
    · exact hv.not_leaf
  intro r rl rm
  apply pt.unchanged_type r cl B
  intro t it ht
  have on' := (A.ring r).has_on (pt.runs r).has it
  have kx : ¬ G.I x (T.hole k) := by rw [mmove.hole _ km,lmove.hole _ kl]; exact nx
  have ky : ¬ G.I y (T.hole k) := by rw [mmove.hole _ km,lmove.hole _ kl]; exact ny
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact rl (A.owner on' hu.1)
  · exact A.shared_out hx hu xu r on'
  · exact kx (A.owner on' hx.1 ▸ it)
  · exact ky (A.owner on' hy.1 ▸ it)
  · exact A.shared_out hy hv yv r on'
  · exact rm (A.owner on' hv.1)

#print axioms promote
end Family
end Network.Net
end

/- 18. Network/Rank.lean -/
section
/-! Coordinatewise maximality with fixed leaf colors suffices for the
rank arguments. We minimize the sum of penalties over this class. -/
namespace Network

theorem minimize {α : Type} (cost : α → Nat) (p : α) :
    ∃ x, ∀ y, cost x ≤ cost y := by
  suffices ∀ n t, cost t ≤ n → ∃ x, ∀ y, cost x ≤ cost y from this _ p (Nat.le_refl _)
  intro n
  induction n with
  | zero => exact fun t h => ⟨t,fun _ => by omega⟩
  | succ n ih =>
    intro t h
    by_cases low : ∃ u, cost u ≤ n
    · obtain ⟨u,hu⟩ := low
      exact ih u hu
    · exact ⟨t,fun y => by have : ¬cost y ≤ n := fun le => low ⟨y,le⟩; omega⟩

namespace Net.Family
open Hue
variable {V E C : Type} {G : Net V E} {S T : G.State C}
    {k l m : C} {x y : V}

def High (A : Family S) :=
  ∀ (U : G.State C) (B : Family U), G.Pinned S.f U.f →
    (∀ k, (A.hue k).rank ≤ (B.hue k).rank) →
    ∀ k, (A.hue k).rank = (B.hue k).rank

def penalty (A : Family S) : List C → Nat
  | [] => 0
  | i :: tail => (2 - (A.hue i).rank) + penalty A tail

theorem monotone {A : Family S} {B : Family T}
    (improve : ∀ k, (A.hue k).rank ≤ (B.hue k).rank) (L : List C) :
    B.penalty L ≤ A.penalty L ∧
    (A.penalty L ≤ B.penalty L → ∀ i ∈ L, (A.hue i).rank = (B.hue i).rank) := by
  induction L with
  | nil => simp [penalty]
  | cons i tail ih =>
    have hi := improve i
    have ub := (B.hue i).bound
    simp only [penalty]
    constructor
    · omega
    · intro h j hj
      rcases List.mem_cons.mp hj with rfl | mem
      · omega
      · exact ih.2 (by omega) _ mem

theorem best (S : G.State C) (L : List C) (covers : ∀ i, i ∈ L) :
    ∃ (U : G.State C) (A : Family U), A.High ∧ G.Pinned S.f U.f := by
  obtain ⟨A⟩ := S.family
  let Candidates := {p : (Σ U : G.State C, Family U) // G.Pinned S.f p.1.f}
  let cost : Candidates → Nat := fun p => p.val.2.penalty L
  obtain ⟨⟨⟨U,B⟩,pin⟩,opt⟩ := minimize cost ⟨⟨S,A⟩,Pinned.refl G S.f⟩
  refine ⟨U,B,?_,pin⟩
  intro T D keep improve i
  exact (monotone improve L).2 (opt ⟨⟨T,D⟩,pin.trans keep⟩) i (covers i)

variable {A : Family S}

theorem High.direct (opt : A.High) (d : A.Direct k x l) : A.hue k = X := by
  apply Classical.byContradiction
  intro ne
  have ox : (A.ring k).On x := by obtain ⟨_,_,h,_⟩ := d; exact h.1
  obtain ⟨i,rfl⟩ := ox
  obtain ⟨U,B,t,_,hl,keep,fix⟩ := d.turn ((A.ring k).side i) ne
  have up : ∀ j, (A.hue j).rank ≤ (B.hue j).rank := by
    intro j
    by_cases eq : j = k
    · subst j
      rw [t.hue]
      exact (A.hue k).bound
    by_cases eq' : j = l
    · subst j
      rw [hl]
      exact (A.hue l).bound
    · rw [(fix j eq eq').2]
      exact Nat.le_refl _
  exact ne ((Hue.inj (opt U B keep.pin up k)).trans t.hue)

theorem High.run (opt : A.High) (long : A.Long)
    (s : (A.ring k).Side x y) (p : A.Shared k x l) (q : A.Shared k y m)
    (low : (A.hue l).rank < (A.hue k).rank) : l = m := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨U,B,hl,hm,keep,fix⟩ := promote long ne s p q
  have up : ∀ j, (A.hue j).rank ≤ (B.hue j).rank := by
    intro j
    by_cases eq : j = l
    · subst j
      rw [hl]
      exact Nat.le_of_lt low
    by_cases eq' : j = m
    · subst j
      rw [hm,←p.same_adj s q]
      exact Nat.le_of_lt low
    · rw [fix j eq eq']
      exact Nat.le_refl _
  have bad := opt U B keep up l
  rw [hl] at bad
  exact (Nat.ne_of_lt low) bad

#print axioms best
#print axioms High.run
end Net.Family
end Network
end

/- 19. Selection/Orient.lean -/
section
/-!
Two matchings admit a common two-coloring. This gives the two-choice
case of the incidence argument for arrows without any finiteness
assumption or external graph library.
-/
namespace Selection

variable {V : Type}

/-- Choose one endpoint of an unordered pair in a consistent way. -/
noncomputable def pick (x y : V) : V :=
  Classical.choose (show ∃ t, t = x ∨ t = y from ⟨x,.inl rfl⟩)

theorem pick_cases (x y : V) : pick x y = x ∨ pick x y = y :=
  Classical.choose_spec (show ∃ t, t = x ∨ t = y from ⟨x,.inl rfl⟩)

theorem pick_symm (x y : V) : pick x y = pick y x := by
  have h : (fun t => t = x ∨ t = y) = (fun t => t = y ∨ t = x) :=
    funext fun _ => propext or_comm
  have aux : ∀ (P Q : V → Prop), P = Q → ∀ (hp : ∃ x, P x) (hq : ∃ x, Q x),
      Classical.choose hp = Classical.choose hq := by
    rintro P _ rfl hp hq
    rfl
  exact aux _ _ h ⟨x,.inl rfl⟩ ⟨y,.inl rfl⟩

theorem prefer (x y : V) (h : x ≠ y) : pick x y = x ↔ ¬pick y x = y := by
  rw [pick_symm]
  have hh := pick_cases y x
  grind

structure Swap (a : V → V) : Prop where
  twice : ∀ x, a (a x) = x
  free : ∀ x, a x ≠ x

theorem Swap.inj {a : V → V} (h : Swap a) : Function.Injective a :=
  fun x y he => (h.twice x).symm.trans ((congrArg a he).trans (h.twice y))

namespace Orientation

def orbit (f : V → V) (x y : V) := ∃ i j, walk f i x = walk f j y

theorem shift (f : V → V) (x : V) : orbit f (f x) = orbit f x := by
  apply funext
  intro y
  apply propext
  constructor
  · rintro ⟨i,j,h⟩
    exact ⟨i+1,j,(walk_succ _ _ _).trans h⟩
  · rintro ⟨i,j,h⟩
    exact ⟨i,j+1,(walk_succ _ _ _).symm.trans (congrArg f h)⟩

theorem no_cross {a b : V → V} (ha : Swap a) (hb : Swap b) (x : V) (k : Nat) :
    walk (a ∘ b) k x ≠ a x := by
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
   match k with
   | 0 => exact (ha.free x).symm
   | 1 =>
    intro h
    exact hb.free x (ha.inj h)
   | k+2 =>
    intro h
    have hb' := ha.inj (show a (b (walk (a ∘ b) (k+1) x)) = a x from h)
    have h' := congrArg b hb'
    rw [hb.twice,walk_succ] at h'
    apply ih k (by omega) ((a ∘ b) x)
    exact h'.trans (ha.twice _).symm

theorem orbits_differ {a b : V → V} (ha : Swap a) (hb : Swap b) (x : V) :
    orbit (a ∘ b) x ≠ orbit (a ∘ b) (a x) := by
  let f := a ∘ b
  have fi : Function.Injective f := fun _ _ h => hb.inj (ha.inj h)
  have cancel : ∀ k, Function.Injective (walk f k) := by
    intro k
    induction k with
    | zero => exact fun _ _ h => h
    | succ k ih => exact fun _ _ h => ih (fi h)
  intro he
  have h : orbit f x (a x) := by
    change orbit (a ∘ b) x (a x)
    rw [he]
    exact ⟨0,0,rfl⟩
  obtain ⟨i,j,hij⟩ := h
  rcases Nat.le_total i j with hle | hle
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm, walk_add] at hij
    exact no_cross ha hb (a x) k (((cancel i) hij).symm.trans (ha.twice _).symm)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Nat.add_comm, walk_add] at hij
    exact no_cross ha hb x k ((cancel j) hij)

/-- Alternate the truth value along both involutions. -/
theorem alternating {a b : V → V} (ha : Swap a) (hb : Swap b) :
    ∃ P : V → Prop, (∀ x, P (a x) ↔ ¬ P x) ∧ (∀ x, P (b x) ↔ ¬ P x) := by
  let f := a ∘ b
  let S := orbit f
  refine ⟨fun x => pick (S x) (S (a x)) = S x, ?_, ?_⟩
  · intro x
    dsimp only
    rw [ha.twice]
    exact prefer _ _ (orbits_differ ha hb x).symm
  · intro x
    have h1 : S (a (b x)) = S x := shift f x
    have h2 : S (b x) = S (a x) := by
      have hh := shift f (b x)
      change S (a (b (b x))) = S (b x) at hh
      rw [hb.twice] at hh
      exact hh.symm
    dsimp only
    rw [h1,h2]
    exact prefer _ _ (orbits_differ ha hb x).symm

/-- A partial matching can be completed by doubling the vertex set
and matching exposed points with their copies. -/
theorem partial_alternating {a : V → V} (ha : Swap a) (R : V → V → Prop)
    (sym : ∀ {x y}, R x y → R y x)
    (funct : ∀ {x y z}, R x y → R x z → y = z)
    (free : ∀ x, ¬R x x) :
    ∃ P : V → Prop, (∀ x, P (a x) ↔ ¬ P x) ∧ (∀ x y, R x y → (P y ↔ ¬ P x)) := by
  classical
  let A : V × Bool → V × Bool := fun p => (a p.1, p.2)
  let B : V × Bool → V × Bool := fun p =>
    if h : ∃ q, R p.1 q then (Classical.choose h,p.2) else (p.1,!p.2)
  have hA : Swap A := by
    constructor
    · rintro ⟨x,t⟩
      simp [A,ha.twice]
    · rintro ⟨x,t⟩ he
      exact ha.free x (congrArg Prod.fst he)
  have hR : ∀ x y, R x y → ∀ t, B (x,t) = (y,t) := by
    intro x y h t
    have hh : ∃ q, R x q := ⟨y,h⟩
    simp only [B,dif_pos hh,funct (Classical.choose_spec hh) h]
  have hB : Swap B := by
    constructor
    · rintro ⟨x,t⟩
      by_cases h : ∃ q, R x q
      · obtain ⟨y,hy⟩ := h
        rw [hR x y hy, hR y x (sym hy)]
      · simp [B,h]
    · rintro ⟨x,t⟩ he
      by_cases h : ∃ q, R x q
      · obtain ⟨y,hy⟩ := h
        rw [hR x y hy] at he
        have hyx : y = x := congrArg Prod.fst he
        exact free x (hyx ▸ hy)
      · cases t <;> simp [B,h] at he
  obtain ⟨P,pa,pb⟩ := alternating hA hB
  refine ⟨fun x => P (x,false),fun x => pa (x,false),?_⟩
  intro x y h
  dsimp only
  rw [←hR x y h false]
  exact pb _

end Orientation
end Selection
end

/- 20. Selection/Geometry.lean -/
section
/-!
Geometry and parity arguments shared by all three types of cycles.
-/
namespace Selection

variable {V C : Type}

theorem otherwise {P Q : Prop} (h : ¬ P → Q) : P ∨ Q :=
  (Classical.em P).elim Or.inl (fun hn => .inr (h hn))

/-- The set described by P contains at most two elements. -/
def Small (P : V → Prop) := ∀ x y z, P x → P y → P z → x = y ∨ x = z ∨ y = z

theorem small_fiber {P : V → Prop} {x y : V} (sub : ∀ p, P p → p = x ∨ p = y) :
    Small P := by
  intro p q r hp hq hr
  have h1 := sub _ hp
  have h2 := sub _ hq
  have h3 := sub _ hr
  grind

namespace Board
variable (b : Board V C)

theorem backward (P : V → Prop) {x y : V} (ho : b.own x = b.own y)
    (hx : P x) (step : ∀ z, b.own z = b.own x → P z → P (b.prev z)) : P y := by
  apply Classical.byContradiction
  intro hy
  apply (b.forward (fun z => ¬ P z) ho.symm hy _ : ¬P x) hx
  intro z hz hn hn'
  apply hn
  simpa using step _ (((b.onext z).trans hz).trans ho.symm) hn'

theorem boundary (P : V → Prop) {x y : V} (ho : b.own x = b.own y)
    (hx : P x) (hy : ¬ P y) : ∃ z, b.own z = b.own x ∧ P z ∧ ¬ P (b.next z) := by
  apply Classical.byContradiction
  intro h
  apply hy
  apply b.forward P ho hx
  exact fun z hz hp => Classical.byContradiction fun hn => h ⟨z,hz,hp,hn⟩

theorem boundary_rev (P : V → Prop) {x y : V} (ho : b.own x = b.own y)
    (hx : P x) (hy : ¬ P y) : ∃ z, b.own z = b.own x ∧ P z ∧ ¬ P (b.prev z) := by
  apply Classical.byContradiction
  intro h
  apply hy
  apply b.backward P ho hx
  exact fun z hz hp => Classical.byContradiction fun hn => h ⟨z,hz,hp,hn⟩

theorem avoid_two (r : b.Rules) (c : C) (P : V → Prop) (hs : Small P)
    (touch : ∀ x, P x → b.Linked x ∨ b.Shared x) :
    ∃ e, b.own e = c ∧ ∀ x, b.Hit e x → ¬ P x := by
  obtain ⟨x,hx,h⟩ := b.same_shade c P
  by_cases h1 : P x
  · have h2 := h.mp h1
    refine ⟨b.next (b.next x), by simp [hx], ?_⟩
    intro y hy h3
    have hn := hs x (b.next x) y h1 h2 h3
    rcases hy with rfl | rfl
    · exact hn.elim (b.len1 x).symm (fun h' =>
        h'.elim (b.len2 x).symm (b.len1 _).symm)
    · exact hn.elim (b.len1 x).symm (fun h' =>
        h'.elim (r.len3 (touch x h1)).symm (b.len2 _).symm)
  · refine ⟨x,hx,?_⟩
    rintro y (rfl | rfl)
    · exact h1
    · exact fun h2 => h1 (h.mpr h2)

def Independent (c : C) (P : V → Prop) :=
  ∀ {x y}, b.own x = c → b.Adj x y → P x → P y → False

/-- An independent set of unavailable vertices plus a matching of
forbidden edges cannot cover an odd cycle unless some forbidden edge
has both outer neighbors unavailable. -/
theorem free_edge (c : C) (P F : V → Prop)
    (ind : b.Independent c P)
    (matching : ∀ x, b.own x = c → F x → ¬ F (b.next x))
    (flank : ∀ x, b.own x = c → F x → P (b.prev x) → P (b.next (b.next x)) → False) :
    ∃ e, b.own e = c ∧ (∀ x, b.Hit e x → ¬ P x) ∧ ¬ F e := by
  apply Classical.byContradiction
  intro h
  have must : ∀ x, b.own x = c → ¬ P x → ¬ P (b.next x) → F x := by
    intro x ho hx hn
    apply Classical.byContradiction
    intro nf
    exact h ⟨x,ho,fun _ hx' => hx'.elim (fun he => he.symm ▸ hx)
      (fun he => he.symm ▸ hn),nf⟩
  obtain ⟨x,hx,iff⟩ := b.same_shade c P
  have h1 : ¬ P x := fun hy => ind hx (b.adj_next _) hy (iff.mp hy)
  have h2 : ¬ P (b.next x) := fun hy => h1 (iff.mpr hy)
  have f := must _ hx h1 h2
  apply flank _ hx f
  · apply Classical.byContradiction
    intro hl
    have ho := (b.oprev x).trans hx
    have g := must _ ho hl (by simpa using h1)
    exact (matching _ ho g) (by simpa using f)
  · exact Classical.byContradiction fun hr =>
      matching _ hx f (must _ ((b.onext x).trans hx) h2 hr)

theorem link_gap_or_dense (r : b.Rules) {x y : V} (xy : b.link x y) :
    (∃ p u, b.own p = b.own x ∧ b.own u = b.own y ∧ b.link p u ∧
      ¬ b.Linked (b.next p) ∧ ¬ b.Linked (b.next (b.next p))) ∨
    (b.Dense (b.own x) ∧ ∀ p u, b.own p = b.own x → b.link p u → b.own u = b.own y) := by
  apply otherwise
  intro h
  let toY := fun p => ∃ u, b.link p u ∧ b.own u = b.own y
  have cover : ∀ z, b.own z = b.own x → toY z ∨ toY (b.next z) := by
    intro z hz
    apply b.forward (fun p => toY p ∨ toY (b.next p)) hz.symm (.inl ⟨_,xy,rfl⟩)
    intro p hp hy
    rcases hy with ⟨u,hpu,hu⟩ | hnext
    · by_cases hq : b.Linked (b.next p)
      · obtain ⟨v,hv⟩ := hq
        exact .inl ⟨v,hv,(r.target (.inl (b.adj_next p)) hpu hv).symm.trans hu⟩
      · have hs : b.Linked (b.next (b.next p)) :=
          Classical.byContradiction fun hn => h ⟨p,u,hp,hu,hpu,hq,hn⟩
        obtain ⟨v,hv⟩ := hs
        exact .inr ⟨v,hv,(r.target (.inr (b.two_next p)) hpu hv).symm.trans hu⟩
    · exact .inl hnext
  constructor
  · intro z hz
    rcases cover z hz with ⟨v,hv,_⟩ | ⟨v,hv,_⟩
    · exact .inl ⟨v,hv⟩
    · exact .inr ⟨v,hv⟩
  · intro p u hp hu
    rcases cover p hp with ⟨v,hv,hv'⟩ | ⟨v,hv,hv'⟩
    · exact (congrArg b.own (r.link_fun hu hv)).trans hv'
    · exact (r.target (.inl (b.adj_next _)) hu hv).trans hv'

theorem dense_info (r : b.Rules) {c : C} (hd : b.Dense c) :
    b.rank c = 2 ∧ (∀ x, b.own x = c → ¬b.Shared x ∧ ¬b.mark x) ∧
    ∃ d, b.Partner c d ∧ ∀ p q, b.own p = c → b.link p q → b.own q = d := by
  obtain ⟨x,hx⟩ := b.point c
  have one : ∃ p q, b.own p = c ∧ b.link p q := by
    rcases hd _ hx with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact ⟨_,_,hx,hq⟩
    · exact ⟨_,_,(b.onext _).trans hx,hq⟩
  obtain ⟨p,q,hp,hq⟩ := one
  refine ⟨hp ▸ r.link_top hq,?_,b.own q,⟨p,q,hp,rfl,hq⟩,?_⟩
  · intro z hz
    rcases hd z hz with h | h
    · exact ⟨fun s => (r.shared_free s).1 h,fun m => r.mark_free m h⟩
    · exact ⟨r.link_adj (b.adj_sym (b.adj_next z)) h,
        fun m => (r.mark_adj (b.adj_next z) m).1 h⟩
  · rcases b.link_gap_or_dense r hq with ⟨s,u,hs,_,_,h1,h2⟩ | h
    · exact False.elim ((hd _ (((b.onext s).trans hs).trans hp)).elim h1 h2)
    · exact fun z v hz => h.2 _ _ (hz.trans hp.symm)

theorem not_aside {c : C} (hs : ¬ b.Dense c) : ¬ b.SetAside c := fun h => hs h.1

theorem clean_top (r : b.Rules) {x : V} (hx : b.rk x = 2) (ns : ¬ b.Down x) :
    ¬ b.Shared x := by
  rintro ⟨y,hy⟩
  have h := r.meet_diff hy
  have hu : b.rk y ≤ 2 := b.bound _
  exact ns ⟨y,hy,by omega⟩

theorem meet_uniq (r : b.Rules) {x y z : V} (h : b.meet x y) (h' : b.meet x z)
    (hcol : b.rk y = b.rk z) : y = z :=
  Classical.byContradiction fun hn => r.meet_diff (r.meet_clique (r.meet_sym h) h' hn) hcol

theorem binary (r : b.Rules) {x y u v : V} (ha : b.Adj x y)
    (hu : b.meet x u) (hv : b.meet y v) :
    (∀ t, b.meet x t → t = u) ∧ (∀ t, b.meet u t → t = x) := by
  have h1 : ∀ t, b.meet x t → t = u := fun _ h =>
    b.meet_uniq r h hu ((r.adj_types ha h hv).trans (r.adj_types ha hu hv).symm)
  refine ⟨h1,?_⟩
  intro t ht
  apply Classical.byContradiction
  intro hn
  have mt := r.meet_clique hu ht (Ne.symm hn)
  exact r.meet_diff ht (congrArg b.rk (h1 t mt).symm)

theorem conflict_sym (r : b.Rules) {e f : V} (h : b.Conflict e f) : b.Conflict f e := by
  rcases h with h | h | ⟨p,q,he,h,hf⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr ⟨q,p,hf,r.meet_sym h,he⟩)

end Board
end Selection
end

/- 21. Selection/Arrows.lean -/
section
namespace Selection.Board
variable {V C : Type} (b : Board V C)

def HasMark (c : C) := ∃ x, b.own x = c ∧ b.mark x

def Multi (c : C) :=
  ∃ x y, b.own x = c ∧ b.own y = c ∧ b.Linked x ∧ b.Linked y ∧ x ≠ y

def Active (c : C) := ¬ b.Dense c ∧ ¬ b.HasMark c ∧ b.Multi c
def Forced (c : C) := (b.HasMark c ∧ b.rank c = 2) ∨ b.Active c
def Flexible (c : C) := b.rank c = 2 ∧ ¬ b.Dense c ∧ ¬ b.Forced c

theorem forced_top (r : b.Rules) {c : C} (h : b.Forced c) : b.rank c = 2 := by
  rcases h with ⟨_,top⟩ | ⟨_,_,p,_,hp,_,⟨q,l⟩,_⟩
  · exact top
  · exact hp ▸ r.link_top l

theorem forced_sparse (r : b.Rules) {c : C} (h : b.Forced c) : ¬ b.Dense c := by
  rcases h with ⟨⟨x,hx,m⟩,_⟩ | a
  · exact fun hd => (b.dense_info r hd).2.1 x hx |>.2 <| m
  · exact a.1

theorem flexible_info {c : C} (h : b.Flexible c) :
    ¬ b.HasMark c ∧ ¬ b.Multi c := by
  have m : ¬ b.HasMark c := fun mm => h.2.2 (.inl ⟨mm,h.1⟩)
  exact ⟨m,fun u => h.2.2 (.inr ⟨h.2.1,m,u⟩)⟩

noncomputable def base (c : C) : V := Classical.choose (b.point c)
@[simp] theorem base_own (c : C) : b.own (b.base c) = c := Classical.choose_spec (b.point c)

/-- Each member of S owns two distinct linked positions. Designate one
linked position per member so no physical link is designated twice. -/
theorem assign_links (r : b.Rules) (S : C → Prop) (hs : ∀ c, S c → b.Multi c) :
    ∃ L : C → V, (∀ c, S c → b.own (L c) = c ∧ b.Linked (L c)) ∧
      ∀ c d, S c → S d → ¬ b.link (L c) (L d) := by
  classical
  let I := {c : C // S c}
  have choices : ∀ i : I, ∃ f : Bool → V,
      (∀ t, b.own (f t) = i.val ∧ b.Linked (f t)) ∧ Function.Injective f := by
    intro i
    obtain ⟨x,y,hx,hy,lx,ly,ne⟩ := hs _ i.property
    refine ⟨fun t => if t then x else y,?_,?_⟩
    · intro t
      cases t
      · exact ⟨hy,ly⟩
      · exact ⟨hx,lx⟩
    · intro u v h
      cases u <;> cases v <;> simp_all
  let f := fun i : I => Classical.choose (choices i)
  have hf := fun i : I => Classical.choose_spec (choices i)
  let val := fun p : I × Bool => f p.1 p.2
  have ho : ∀ p, b.own (val p) = p.1.val := fun p => ((hf _).1 p.2).1
  have hval : Function.Injective val := by
    rintro ⟨i,t⟩ ⟨j,u⟩ he
    have hij : i = j := Subtype.ext (((ho _).symm.trans (congrArg b.own he)).trans (ho _))
    subst j
    exact congrArg (Prod.mk i) ((hf i).2 he)
  let a := fun p : I × Bool => (p.1,!p.2)
  let R := fun p q => b.link (val p) (val q)
  have ha : Swap a := by
    constructor
    · rintro ⟨i,t⟩
      simp [a]
    · rintro ⟨i,t⟩
      cases t <;> simp [a]
  obtain ⟨P,hp,hr⟩ := Orientation.partial_alternating ha R
    (fun h => r.link_sym h) (fun h h' => hval (r.link_fun h h'))
    (fun _ h => r.link_diff h rfl)
  let t := fun i : I => if P (i,true) then true else false
  have ht : ∀ i, P (i,t i) := by
    intro i
    unfold t
    split
    · assumption
    · exact (hp (i,true)).mpr (by assumption)
  refine ⟨fun c => if h : S c then f ⟨c,h⟩ (t ⟨c,h⟩) else b.base c,?_,?_⟩
  · intro c hc
    dsimp only
    rw [dif_pos hc]
    exact (hf ⟨c,hc⟩).1 _
  · intro c d hc hd
    dsimp only
    rw [dif_pos hc, dif_pos hd]
    intro h
    exact (hr _ _ h).mp (ht ⟨d,hd⟩) (ht ⟨c,hc⟩)

/-- First two positions beyond a mark or beyond a link to d.
A mark is denoted by a loop in the bookkeeping function. -/
structure First (c d : C) (e : V) : Prop where
  own : b.own e = c
  clean : b.Clean e
  free : ¬ b.Linked (b.next e) ∧ ¬ b.mark (b.next e)
  anchor : (b.mark (b.prev e) ∧ d = c) ∨ ∃ u, b.link (b.prev e) u ∧ b.own u = d

theorem First.plain {b : Board V C} {c d : C} {e : V} (h : b.First c d e) :
    b.Plain e := by
  rintro _ (rfl | rfl)
  · exact ⟨h.clean.1,h.clean.2.1⟩
  · exact h.free

theorem First.used {b : Board V C} {c d : C} {e x : V} (h : b.First c d e)
    (hx : b.Hit e x) (hsh : b.Shared x) : x = b.next e :=
  hx.elim (fun he => False.elim (h.clean.2.2 (he ▸ hsh))) id

/-- The same first two positions, allowing either direction from
the witnessing mark or link. -/
def Anchor (c d : C) (p : V) :=
  (b.mark p ∧ d = c) ∨ ∃ u, b.link p u ∧ b.own u = d

structure Facing (c d : C) (e : V) : Prop where
  own : b.own e = c
  plain : b.Plain e
  dir : (b.Clean e ∧ b.Anchor c d (b.prev e)) ∨
    (b.Clean (b.next e) ∧ b.Anchor c d (b.next (b.next e)))

open Classical in
noncomputable def focus (e : V) : V := if b.Clean e then b.next e else e
open Classical in
noncomputable def back (e : V) : V :=
  if b.Clean e then b.prev e else b.next (b.next e)

theorem focus_own (e : V) : b.own (b.focus e) = b.own e := by
  unfold focus
  split <;> simp

theorem back_own (e : V) : b.own (b.back e) = b.own e := by
  unfold back
  split <;> simp

theorem focus_two (e : V) : b.Two (b.focus e) (b.back e) := by
  unfold focus back Two
  split <;> simp

namespace Facing
variable {b} {c d : C} {e x : V}

theorem ofFirst (h : b.First c d e) : b.Facing c d e :=
  ⟨h.own,h.plain,.inl ⟨h.clean,h.anchor⟩⟩

theorem used (h : b.Facing c d e) (hx : b.Hit e x) (sh : b.Shared x) :
    x = b.focus e := by
  unfold focus
  split
  · rename_i he
    exact hx.resolve_left (fun eq => he.2.2 (eq ▸ sh))
  · rename_i he
    have clean := (h.dir.resolve_left (fun t => he t.1)).1
    exact hx.resolve_right (fun eq => clean.2.2 (eq ▸ sh))

theorem witness (h : b.Facing c d e) (act : ¬b.Silent e) :
    b.Anchor c d (b.back e) := by
  unfold back
  split
  · rename_i he
    rcases h.dir with ht | ht
    · exact ht.2
    apply False.elim
    apply act
    rintro _ (rfl | rfl)
    · exact he.2.2
    · exact ht.1.2.2
  · rename_i he
    exact (h.dir.resolve_left (fun t => he t.1)).2

theorem sole (h : b.Facing c d e) (r : b.Rules) (act : ¬b.Silent e)
    (near : b.Near e x) (link : b.Linked x) : x = b.back e := by
  have sh : b.Shared (b.focus e) :=
    Classical.byContradiction fun no => act (fun p hp s => no (h.used hp s ▸ s))
  rcases near with hit | t | t
  · exact False.elim ((h.plain x hit).1 link)
  · subst x
    unfold focus at sh
    unfold back
    split
    · rfl
    · rename_i bad
      rw [if_neg bad] at sh
      exact False.elim (r.link_adj (b.adj_prev _) link sh)
  · subst x
    unfold focus at sh
    unfold back
    split
    · rename_i good
      rw [if_pos good] at sh
      exact False.elim (r.link_adj (b.adj_sym (b.adj_next _)) link sh)
    · rfl

end Facing

/-- A backup link can be found on the target side avoiding the mate of any
specified link, whenever two distinct cycles choose each other. -/
def Backups (c d : C) := ∀ p u, b.own p = c → b.link p u → b.own u = d →
  ∃ v w, b.own v = d ∧ b.link v w ∧ b.own w = c ∧ v ≠ u

structure Arrows where
  aim : C → C
  first : C → V
  early : ∀ c, b.Forced c → b.Facing c (aim c) (first c)
  backup : ∀ c d, b.Forced c → b.Forced d → c ≠ d → aim c = d → aim d = c →
    b.Backups c d

theorem arrows (r : b.Rules) : Nonempty b.Arrows := by
  classical
  obtain ⟨L,hl,hno⟩ := b.assign_links r b.Active (fun _ h => h.2.2)
  have hU : ∀ c, ∃ u, b.Active c → b.link (L c) u := by
    intro c
    by_cases h : b.Active c
    · obtain ⟨u,hu⟩ := (hl c h).2
      exact ⟨u,fun _ => hu⟩
    · exact ⟨b.base c,fun a => False.elim (h a)⟩
  let U := fun c => Classical.choose (hU c)
  have hu : ∀ c, b.Active c → b.link (L c) (U c) :=
    fun c => Classical.choose_spec (hU c)
  let aim := fun c => if b.Active c then b.own (U c) else c
  have initial : ∀ c, ∃ e, b.Forced c → b.First c (aim c) e := by
    intro c
    by_cases m : b.HasMark c
    · obtain ⟨p,hp,hm⟩ := m
      have na : ¬b.Active c := fun a => a.2.1 ⟨p,hp,hm⟩
      exact ⟨_,fun _ => ⟨(b.onext p).trans hp,r.mark_adj (b.adj_next p) hm,
        r.mark_two (b.two_next p) hm,.inl ⟨by simpa using hm,by simp [aim,na]⟩⟩⟩
    by_cases a : b.Active c
    · have lo := (hl c a).1
      rcases b.link_gap_or_dense r (hu c a) with ⟨p,v,hp,hv,pv,n1,n2⟩ | bad
      · have o1 := (b.onext p).trans (hp.trans lo)
        have o2 := (b.onext _).trans o1
        refine ⟨b.next p,fun _ => ⟨o1,⟨n1,fun mm => m ⟨_,o1,mm⟩,
          r.link_adj (b.adj_next p) ⟨_,pv⟩⟩,⟨n2,fun mm => m ⟨_,o2,mm⟩⟩,
          .inr ⟨v,by simpa using pv,by simpa [aim,a] using hv⟩⟩⟩
      · exact False.elim (a.1 (lo ▸ bad.1))
    · exact ⟨b.base c,fun h => False.elim (h.elim (fun t => m t.1) a)⟩
  refine ⟨aim,fun c => Classical.choose (initial c),fun c h => Facing.ofFirst (Classical.choose_spec (initial c) h),?_⟩
  intro c d _ _ ne ac ad
  have ca : b.Active c := Classical.byContradiction fun h => ne (by simpa [aim,h] using ac)
  have da : b.Active d := Classical.byContradiction fun h => ne.symm (by simpa [aim,h] using ad)
  have oc : b.own (U c) = d := by simpa [aim,ca] using ac
  have od : b.own (U d) = c := by simpa [aim,da] using ad
  intro p u _ _ _
  by_cases k : U c = u
  · refine ⟨L d,U d,(hl d da).1,hu d da,od,?_⟩
    intro he
    exact hno c d ca da ((k.trans he.symm) ▸ hu c ca)
  · exact ⟨U c,L c,oc,r.link_sym (hu c ca),(hl c ca).1,k⟩

end Selection.Board
end

/- 22. Selection/Fixed.lean -/
section
/-! Repair simultaneous requests on a mutual pair and record the properties
of the fixed choices that will be used on lower cycles. -/
namespace Selection.Board

variable {V C : Type} (b : Board V C)

def Clear (e : V) := ∀ p, b.Hit e p → ¬b.mark p

/-- A replacement edge can see links only to a fixed cycle, and no
link at one of its endpoints reaches that fixed edge or a neighbor. -/
def Guard (f : C → V) (e : V) := ∀ x y, b.Near e x → b.link x y →
  b.Forced (b.own y) ∧ (b.Hit e x → ¬ b.Near (f (b.own y)) y)

theorem near_hit {e x p : V} (hx : b.Near e x) (hp : b.Hit e p) :
    x = p ∨ b.Adj x p ∨ b.Two x p := by
  rcases hp with rfl | rfl <;> rcases hx with (rfl | rfl) | rfl | rfl <;>
    simp [Adj, Two]

theorem linked_hit (r : b.Rules) {e x : V} (hx : b.Hit e x) (hl : b.Linked x) :
    b.Clear e ∧ b.Silent e := by
  have aux : ∀ y, b.Hit e y → ¬ b.mark y ∧ ¬ b.Shared y := by
    intro y hy
    by_cases he : x = y
    · subst y
      exact ⟨fun m => r.mark_free m hl,fun s => (r.shared_free s).1 hl⟩
    · have ha := b.two_hit hx hy he
      exact ⟨fun m => (r.mark_adj (b.adj_sym ha) m).1 hl,r.link_adj ha hl⟩
  exact ⟨fun y h => (aux y h).1,fun y h => (aux y h).2⟩

theorem near_target (r : b.Rules) {e x y p q : V} (hx : b.Near e x)
    (hp : b.Hit e p) (xy : b.link x y) (pq : b.link p q) : b.own y = b.own q := by
  rcases b.near_hit hx hp with h | h
  · subst x
    exact congrArg _ (r.link_fun xy pq)
  · exact r.target h xy pq

theorem incident_avoid {x y : V} (ne : x ≠ y) : ∃ e, b.Hit e x ∧ ¬ b.Hit e y := by
  by_cases h : y = b.next x
  · exact ⟨b.prev x,.inr (b.np x).symm,fun hy => hy.elim
      (fun hh => b.gap (hh.symm.trans h)) (fun hh => ne (hh.trans (b.np x)).symm)⟩
  · exact ⟨x,b.left _,fun hy => hy.elim ne.symm h⟩

structure Policy where
  f : C → V
  a : C → C
  own : ∀ c, b.Forced c → b.own (f c) = c
  clear : ∀ c, b.Forced c → b.Clear (f c)
  safe : ∀ c, b.Forced c → b.Plain (f c) ∨ b.Guard f (f c)
  witness : ∀ c, b.Forced c → ¬ b.Silent (f c) → b.Facing c (a c) (f c)
  separate : ∀ c d, b.Forced c → b.Forced d → ¬ b.Silent (f c) →
    ¬ b.Silent (f d) → c ≠ d → a c = d → a d ≠ c

namespace Arrows

variable {b} (A : b.Arrows)

def adjust (c : C) := b.Forced c ∧ b.Forced (A.aim c) ∧
  A.aim c ≠ c ∧ A.aim (A.aim c) = c ∧ ¬ b.Silent (A.first c) ∧
  ¬ b.Silent (A.first (A.aim c)) ∧ pick c (A.aim c) = A.aim c

theorem skip_mate {c : C} (h : A.adjust c) : ¬ A.adjust (A.aim c) := by
  intro g
  obtain ⟨_,_,ne,eq,_,_,p⟩ := h
  have q := g.2.2.2.2.2.2
  rw [eq,pick_symm,p] at q
  exact ne q

/-- Build the replacement before defining the final policy. The unique
possible target is the other member of the mutual pair. -/
theorem replacement (r : b.Rules) {c : C} (h : A.adjust c) :
    ∃ e, b.own e = c ∧ b.Clear e ∧ b.Silent e ∧
      (∃ p, b.Hit e p ∧ b.Linked p) ∧
      ∀ x y, b.Near e x → b.link x y →
        b.own y = A.aim c ∧ (b.Hit e x → ¬ b.Near (A.first (A.aim c)) y) := by
  let d := A.aim c
  obtain ⟨fc,fd,ne,dc,_,s,_⟩ := h
  have fst := A.early d fd
  let t := A.first d
  have mate : ∃ u, b.link (b.back t) u ∧ b.own u = c := by
    rcases fst.witness s with ⟨_,bad⟩ | ⟨u,pu,hu⟩
    · exact False.elim (ne (bad.symm.trans dc))
    · exact ⟨u,pu,hu.trans dc⟩
  obtain ⟨u,pu,ou⟩ := mate
  obtain ⟨v,w,ov,vw,ow,vu⟩ := A.backup d c fd fc ne dc rfl
    _ _ ((b.back_own t).trans fst.own) pu ou
  obtain ⟨e,ev,eu⟩ := b.incident_avoid vu
  have good := b.linked_hit r ev ⟨_,vw⟩
  refine ⟨e,(b.hit_own ev).symm.trans ov,good.1,good.2,⟨v,ev,w,vw⟩,?_⟩
  intro x y hx xy
  refine ⟨(b.near_target r hx ev xy vw).trans ow,?_⟩
  intro ex ny
  have hy := fst.sole r s ny ⟨x,r.link_sym xy⟩
  have eq := r.link_fun (r.link_sym xy) (hy.symm ▸ pu : b.link y u)
  exact eu (eq ▸ ex)

include A in
theorem policy_choice (r : b.Rules) : ∃ P : b.Policy,
    P.a = A.aim ∧ ∀ c, P.f c = A.first c ∨
      (A.adjust c ∧ (∃ p, b.Hit (P.f c) p ∧ b.Linked p) ∧
        ∀ x y, b.Near (P.f c) x → b.link x y → b.own y = A.aim c) := by
  classical
  have core : ∀ c, ∃ e, (¬ A.adjust c → e = A.first c) ∧
      (A.adjust c → b.own e = c ∧ b.Clear e ∧ b.Silent e ∧
        (∃ p, b.Hit e p ∧ b.Linked p) ∧
        ∀ x y, b.Near e x → b.link x y →
          b.own y = A.aim c ∧ (b.Hit e x → ¬ b.Near (A.first (A.aim c)) y)) := by
    intro c
    by_cases h : A.adjust c
    · obtain ⟨e,he⟩ := A.replacement r h
      exact ⟨e,fun hh => False.elim (hh h),fun _ => he⟩
    · exact ⟨A.first c,fun _ => rfl,fun hh => False.elim (h hh)⟩
  let f := fun c => Classical.choose (core c)
  have hf := fun c => Classical.choose_spec (core c)
  have same : ∀ c, ¬b.Silent (f c) → ¬A.adjust c ∧ f c = A.first c := by
    intro c hn
    have no : ¬A.adjust c := fun h => hn ((hf c).2 h).2.2.1
    exact ⟨no,(hf c).1 no⟩
  have choice : ∀ c, f c = A.first c ∨
      (A.adjust c ∧ (∃ p, b.Hit (f c) p ∧ b.Linked p) ∧
        ∀ x y, b.Near (f c) x → b.link x y → b.own y = A.aim c) := by
    intro c
    by_cases h : A.adjust c
    · obtain ⟨_,_,_,use,guard⟩ := (hf c).2 h
      exact .inr ⟨h,use,fun x y hx xy => (guard x y hx xy).1⟩
    exact .inl ((hf c).1 h)
  refine ⟨⟨f,A.aim,?_,?_,?_,?_,?_⟩,rfl,choice⟩
  · intro c fc
    by_cases h : A.adjust c
    · exact ((hf c).2 h).1
    · exact (congrArg b.own ((hf c).1 h)).trans (A.early c fc).own
  · intro c fc
    by_cases h : A.adjust c
    · exact ((hf c).2 h).2.1
    · have eq : f c = A.first c := (hf c).1 h
      rw [eq]
      exact fun _ h => ((A.early c fc).plain _ h).2
  · intro c fc
    by_cases h : A.adjust c
    · right
      intro x y hx xy
      obtain ⟨ho,safe⟩ := ((hf c).2 h).2.2.2.2 x y hx xy
      have eq : f (A.aim c) = A.first (A.aim c) := (hf _).1 (A.skip_mate h)
      rw [ho,eq]
      exact ⟨h.2.1,safe⟩
    · left
      have eq : f c = A.first c := (hf c).1 h
      rw [eq]
      exact A.early c fc |>.plain
  · intro c fc hn
    rw [(same c hn).2]
    exact A.early c fc
  · intro c d fc fd hc hd ne ac ad
    obtain ⟨nc,ec⟩ := same c hc
    obtain ⟨nd,ed⟩ := same d hd
    rw [ec] at hc
    rw [ed] at hd
    rcases pick_cases c d with h | h
    · apply nd
      unfold adjust
      rw [ad, pick_symm]
      exact ⟨fd,fc,ne,ac,hd,hc,h⟩
    · apply nc
      unfold adjust
      rw [ac]
      exact ⟨fc,fd,ne.symm,ad,hc,hd,h⟩

include A in
theorem policy (r : b.Rules) : Nonempty b.Policy := by
  obtain ⟨P,_⟩ := A.policy_choice r
  exact ⟨P⟩

end Arrows

theorem fixed (r : b.Rules) : Nonempty b.Policy := by
  obtain ⟨A⟩ := b.arrows r
  exact A.policy r

end Selection.Board
end

/- 23. Selection/Runs.lean -/
section
/-! Runs of consecutive positions meeting lower cycles. The alternatives
use the boundary of the run, unless it fills the entire cycle. -/
namespace Selection.Board

variable {V C : Type} (b : Board V C)

def DownPair (c : C) := ∃ x, b.own x = c ∧ b.Down x ∧ b.Down (b.next x)
def Defer (c : C) := ¬b.Dense c ∧ ¬b.Forced c ∧ b.DownPair c

def To (d : C) (p : V) := ∃ u, b.meet p u ∧ b.own u = d

/-- A request for u on the lower cycle can only come from c. -/
def Exclusive (c : C) (u : V) :=
  b.rk u < b.rank c ∧ b.To c u ∧ (∀ x, b.meet u x → b.own x = c) ∧
  ∃ x y, b.meet x u ∧ b.Adj x y ∧ b.Shared y

/-- Every endpoint is next to some member of a shared run. -/
def Supported (e : V) := ∀ p, b.Hit e p → ∃ t, b.Adj p t ∧ b.Shared t

/-- An edge uses at most this one shared center. -/
def One (c : C) (u : V) :=
  b.Exclusive c u ∧ ∃ e, b.own e = c ∧ b.Plain e ∧ b.Supported e ∧
    ∀ p q, b.Hit e p → b.meet p q → q = u

def Full (c d : C) :=
  b.rank d < b.rank c ∧ (∀ x, b.own x = c → b.Shared x) ∧
  ∀ x y, b.own x = c → b.meet x y → b.own y = d

theorem growing (r : b.Rules) {c d : C} (lo : b.rank d < b.rank c) {x y : V}
    (ox : b.own x = c) (ha : b.Adj x y) (tx : b.To d x) :
    ∀ z, b.meet y z → b.own z = d := by
  obtain ⟨u,xu,ou⟩ := tx
  intro z yz
  have h : b.rk u < b.rk x := by simpa [rk,ou,ox] using lo
  exact (r.adj_down ha xu yz h).symm.trans ou

theorem at_end (r : b.Rules) {c d : C} (lo : b.rank d < b.rank c)
    {x y z : V} (ox : b.own x = c) (ha : b.Adj x y) (hz : b.Adj x z)
    (tx : b.To d x) (sy : b.Shared y) (nz : ¬b.To d z) :
    ∃ u, b.meet x u ∧ b.own u = d ∧ b.One c u := by
  have ns : ¬b.Shared z := by
    intro sz
    obtain ⟨w,zw⟩ := sz
    exact nz ⟨w,zw,b.growing r lo ox hz tx w zw⟩
  obtain ⟨u,xu,ou⟩ := tx
  obtain ⟨v,yv⟩ := sy
  have bin := b.binary r ha xu yv
  have sx : b.Shared x := ⟨u,xu⟩
  have nzl : ¬b.Linked z := fun hz' => r.link_adj (b.adj_sym hz) hz' sx
  have nzm : ¬b.mark z := fun hz' => (r.mark_adj (b.adj_sym hz) hz').2.2 sx
  obtain ⟨e,ex,_,hits⟩ := b.adj_hits hz
  refine ⟨u,xu,ou,⟨by simpa [rk,ou] using lo,⟨x,r.meet_sym xu,ox⟩,
    (fun w hw => (congrArg _ (bin.2 w hw)).trans ox),x,y,xu,ha,⟨v,yv⟩⟩,
    e,(b.hit_own ex).symm.trans ox,?_,?_,?_⟩
  · intro p hp
    rcases hits _ hp with rfl | rfl
    · exact r.shared_free sx
    · exact ⟨nzl,nzm⟩
  · intro p hp
    rcases hits _ hp with rfl | rfl
    · exact ⟨_,ha,v,yv⟩
    · exact ⟨_,b.adj_sym hz,sx⟩
  · intro p q hp pq
    rcases hits _ hp with rfl | rfl
    · exact bin.1 q pq
    · exact False.elim (ns ⟨q,pq⟩)

theorem alternatives (r : b.Rules) {c : C} (pair : b.DownPair c) :
    (∃ d, b.Full c d) ∨ (∃ u v, b.own u = b.own v ∧ u ≠ v ∧ b.One c u ∧ b.One c v) := by
  obtain ⟨x,ox,⟨u,xu,lu⟩,⟨v,xv,_⟩⟩ := pair
  let d := b.own u
  have lo : b.rank d < b.rank c := by
    change b.rank d < b.rank (b.own x) at lu
    exact ox ▸ lu
  have tx : b.To d x := ⟨_,xu,rfl⟩
  have tn : b.To d (b.next x) := ⟨_,xv,(r.adj_down (b.adj_next _) xu xv lu).symm⟩
  by_cases h : ∀ y, b.own y = c → b.To d y
  · left
    refine ⟨d,lo,?_,?_⟩
    · intro z hz
      obtain ⟨w,zw,_⟩ := h z hz
      exact ⟨w,zw⟩
    · intro z w hz zw
      exact b.growing r lo ((b.oprev z).trans hz) (b.adj_prev z)
        (h _ ((b.oprev z).trans hz)) _ zw
  right
  have notall : ∃ y, b.own y = c ∧ ¬b.To d y := by
    apply Classical.byContradiction
    exact fun hn => h (fun y hy => Classical.byContradiction fun h' => hn ⟨y,hy,h'⟩)
  obtain ⟨y,oy,ny⟩ := notall
  let P := fun z => b.To d z ∧ b.To d (b.prev z)
  let Q := fun z => b.To d z ∧ b.To d (b.next z)
  have pn : P (b.next x) := ⟨tn,by simpa using tx⟩
  obtain ⟨i,oi,⟨ti,ti'⟩,ni⟩ := b.boundary P
    (((b.onext x).trans ox).trans oy.symm) pn (fun p => ny p.1)
  obtain ⟨j,oj,⟨tj,tj'⟩,nj⟩ := b.boundary_rev Q
    (ox.trans oy.symm) ⟨tx,tn⟩ (fun p => ny p.1)
  have noti : ¬b.To d (b.next i) := fun t => ni ⟨t,by simpa using ti⟩
  have notj : ¬b.To d (b.prev j) := fun t => nj ⟨t,by simpa using tj⟩
  have ne : i ≠ j := by
    intro he
    exact noti (he.symm ▸ tj')
  obtain ⟨a,ia,_⟩ := ti'
  obtain ⟨w,jw,_⟩ := tj'
  have ci := oi.trans ((b.onext x).trans ox)
  have cj := oj.trans ox
  obtain ⟨s,is',os,one⟩ := b.at_end r lo ci (b.adj_sym (b.adj_prev i)) (b.adj_next i)
    ti ⟨_,ia⟩ noti
  obtain ⟨t,jt,ot,two⟩ := b.at_end r lo cj (b.adj_next j) (b.adj_sym (b.adj_prev j))
    tj ⟨_,jw⟩ notj
  refine ⟨s,t,os.trans ot.symm,?_,one,two⟩
  intro hst
  subst t
  exact ne (b.meet_uniq r (r.meet_sym is') (r.meet_sym jt) (by simp [rk,ci,cj]))

/-- A request records a single unordered pair. No request means the upper
cycle can respond to every lower edge. -/
abbrev Request (V : Type) := Option (V × V)

def Ready (c : C) (g : C → V) (e : V) := b.own e = c ∧ b.Plain e ∧ b.Supported e ∧
  ∀ p q, b.Hit e p → b.meet p q → b.rk q < b.rank c ∧ ¬ b.Hit (g (b.own q)) q

structure Menu (c : C) (req : Request V) : Prop where
  info : ∀ u v, req = some (u,v) →
    b.own u = b.own v ∧ u ≠ v ∧ b.Exclusive c u ∧ b.Exclusive c v
  respond : ∀ g : C → V, (∀ u v, req = some (u,v) →
    ¬ (b.Hit (g (b.own u)) u ∧ b.Hit (g (b.own u)) v)) → ∃ e, b.Ready c g e

theorem menu_full (r : b.Rules) {c d : C} (full : b.Full c d) : b.Menu c none := by
  rcases full with ⟨lo,s,only⟩
  refine ⟨(fun _ _ h => nomatch h),?_⟩
  intro g _
  let bad := fun x => b.own x = c ∧ ∃ y, b.meet x y ∧ b.Hit (g d) y
  have small : Small bad := by
    rintro x y z ⟨ox,u,xu,hu⟩ ⟨oy,v,yv,hv⟩ ⟨oz,w,zw,hw⟩
    have hs := small_fiber (P := b.Hit (g d)) (x := g d) (y := b.next (g d)) (fun _ h => h)
    rcases hs u v w hu hv hw with h | h | h
    · subst v
      exact .inl (b.meet_uniq r (r.meet_sym xu) (r.meet_sym yv) (by simp [rk,ox,oy]))
    · subst w
      exact .inr (.inl (b.meet_uniq r (r.meet_sym xu) (r.meet_sym zw) (by simp [rk,ox,oz])))
    · subst w
      exact .inr (.inr (b.meet_uniq r (r.meet_sym yv) (r.meet_sym zw) (by simp [rk,oy,oz])))
  obtain ⟨e,oe,ok⟩ := b.avoid_two r c bad small
    (fun x h => .inr (s x h.1))
  have filled : b.Supported e := fun p hp =>
    ⟨_,b.adj_next p,s _ ((b.onext p).trans ((b.hit_own hp).trans oe))⟩
  refine ⟨e,oe,fun x h => r.shared_free (s x ((b.hit_own h).trans oe)),filled,?_⟩
  intro p q hp pq
  have op := (b.hit_own hp).trans oe
  have oq := only _ _ op pq
  refine ⟨by simpa [rk,oq] using lo,?_⟩
  rw [oq]
  exact fun h => ok _ hp ⟨op,q,pq,h⟩

theorem menu_one {c : C} {u : V} (h : b.One c u) {g : C → V}
    (ok : ¬ b.Hit (g (b.own u)) u) : ∃ e, b.Ready c g e := by
  obtain ⟨h,e,oe,plain,sup,only⟩ := h
  refine ⟨e,oe,plain,sup,?_⟩
  intro p q hp pq
  rw [only _ _ hp pq]
  exact ⟨h.1,ok⟩

theorem menu (r : b.Rules) {c : C} (pair : b.DownPair c) : ∃ req, b.Menu c req := by
  rcases b.alternatives r pair with ⟨d,h⟩ | ⟨u,v,ho,ne,one,two⟩
  · exact ⟨none,b.menu_full r h⟩
  refine ⟨some (u,v),?_,?_⟩
  · intro p q eq
    cases eq
    exact ⟨ho,ne,one.1,two.1⟩
  · intro g ok
    by_cases hit : b.Hit (g (b.own u)) u
    · exact b.menu_one two (g := g) (by rw [←ho]; exact fun h => ok u v rfl ⟨hit,h⟩)
    · exact b.menu_one one hit

end Selection.Board
end

/- 24. Selection/Restrictions.lean -/
section
/-! Control of blocked positions and forbidden edges, including their
possible overlap at a center meeting all three types. -/
namespace Selection.Board

variable {V C : Type} (b : Board V C)

structure Requests where
  req : C → Request V
  definedAt : ∀ c, b.Defer c → b.Menu c (req c)
  noneAt : ∀ c, ¬b.Defer c → req c = none

theorem requests (r : b.Rules) : Nonempty b.Requests := by
  classical
  have aux : ∀ c, ∃ a, (b.Defer c → b.Menu c a) ∧ (¬b.Defer c → a = none) := by
    intro c
    by_cases h : b.Defer c
    · obtain ⟨a,m⟩ := b.menu r h.2.2
      exact ⟨a,fun _ => m,fun hh => False.elim (hh h)⟩
    · exact ⟨none,fun hh => False.elim (h hh),fun _ => rfl⟩
  exact ⟨fun c => Classical.choose (aux c),fun c => (Classical.choose_spec (aux c)).1,
    fun c => (Classical.choose_spec (aux c)).2⟩

theorem exclusive_unique {c d : C} {x : V} (hc : b.Exclusive c x) (hd : b.Exclusive d x) :
    c = d := by
  obtain ⟨p,xp,op⟩ := hc.2.1
  exact op.symm.trans (hd.2.2.1 p xp)

theorem upward {c : C} {x : V} (h : b.Exclusive c x) :
    ∃ u, b.meet x u ∧ b.rk x < b.rk u := by
  obtain ⟨u,xu,ou⟩ := h.2.1
  exact ⟨u,xu,by simpa [rk,ou] using h.1⟩

theorem separated_types (r : b.Rules) {x y u : V} (adj : b.Adj x y)
    (xu : b.meet x u) (hi : b.rk x < b.rk u) : ¬ b.Down y ∧ ¬ b.Linked y := by
  constructor
  · rintro ⟨v,yv,lo⟩
    have eq := r.adj_types adj xu yv
    have hxy : b.rk x = b.rk y := congrArg b.rank (b.adj_own adj)
    omega
  · exact fun l => r.link_adj (b.adj_sym adj) l ⟨u,xu⟩

namespace Requests
variable {b} (R : b.Requests)

def Ban (e : V) := ∃ c u v, R.req c = some (u,v) ∧ b.Hit e u ∧ b.Hit e v

theorem info {c : C} {u v : V} (h : R.req c = some (u,v)) :
    b.Defer c ∧ b.own u = b.own v ∧ u ≠ v ∧ b.Exclusive c u ∧ b.Exclusive c v := by
  have hd : b.Defer c := by
    apply Classical.byContradiction
    intro hn
    rw [R.noneAt c hn] at h
    contradiction
  exact ⟨hd,(R.definedAt c hd).info _ _ h⟩

theorem ends {e : V} (ban : R.Ban e) :
    ∃ c, b.Defer c ∧ b.Exclusive c e ∧ b.Exclusive c (b.next e) ∧
    (R.req c = some (e,b.next e) ∨ R.req c = some (b.next e,e)) := by
  obtain ⟨c,u,v,h,hu,hv⟩ := ban
  obtain ⟨hd,_,ne,eu,ev⟩ := R.info h
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact False.elim (ne rfl)
  · exact ⟨c,hd,eu,ev,.inl h⟩
  · exact ⟨c,hd,ev,eu,.inr h⟩
  · exact False.elim (ne rfl)

theorem matching {e : V} (ban : R.Ban e) : ¬ R.Ban (b.next e) := by
  intro ban'
  obtain ⟨c,_,_,hc,h⟩ := R.ends ban
  obtain ⟨d,_,hd,_,g⟩ := R.ends ban'
  have eq := b.exclusive_unique hc hd
  subst d
  have n1 := b.len1 e
  have n2 := b.len2 e
  grind

theorem no_ban {e : V} (no : ∀ x y, b.Hit e x → b.meet x y → ¬ b.rk x < b.rk y) :
    ¬ R.Ban e := by
  intro h
  obtain ⟨_,_,ex,_,_⟩ := R.ends h
  obtain ⟨u,eu,hi⟩ := b.upward ex
  exact no _ _ (b.left _) eu hi

end Requests

namespace Policy
variable {b} (P : b.Policy)

def Sends (d : C) (x : V) :=
  b.Forced d ∧ ∃ u, b.Hit (P.f d) u ∧ b.meet x u

def Block (x : V) := ∃ d, P.Sends d x

theorem usage (r : b.Rules) {d : C} {x : V} (h : P.Sends d x) :
    ¬ b.Silent (P.f d) ∧ b.meet x (b.focus (P.f d)) ∧
      b.own (b.focus (P.f d)) = d ∧ b.rk (b.focus (P.f d)) = 2 := by
  obtain ⟨fd,u,hu,xu⟩ := h
  have sh : b.Shared u := ⟨x,r.meet_sym xu⟩
  have ns : ¬b.Silent (P.f d) := fun si => si _ hu sh
  have eq := (P.witness d fd ns).used hu sh
  have ho := (b.focus_own _).trans (P.own d fd)
  exact ⟨ns,eq ▸ xu,ho,by simp [rk,ho,b.forced_top r fd]⟩

theorem up (r : b.Rules) {x : V} (h : P.Block x) :
    ∃ u, b.meet x u ∧ b.rk x < b.rk u := by
  obtain ⟨_,s⟩ := h
  obtain ⟨_,m,_,rk⟩ := P.usage r s
  have ne := r.meet_diff m
  have bound : b.rk x ≤ 2 := b.bound _
  exact ⟨_,m,by omega⟩

theorem diff (r : b.Rules) {x y : V} {d c : C} (hx : P.Sends d x)
    (hy : P.Sends c y) (ho : b.own x = b.own y) (ne : x ≠ y) : d ≠ c := by
  intro eq
  subst c
  have x' := (P.usage r hx).2.1
  have y' := (P.usage r hy).2.1
  exact ne (b.meet_uniq r (r.meet_sym x') (r.meet_sym y') (congrArg b.rank ho))

/-- Use transfer in just one direction. -/
theorem force (r : b.Rules) {x y v : V} {d c : C} (adj : b.Adj x y)
    (hx : P.Sends d x) (yv : b.meet y v) (ov : b.own v = c)
    (rv : b.rk v = 2) (ne : d ≠ c) : P.a d = c ∧ b.Partner c d := by
  obtain ⟨ns,xu,ou,ru⟩ := P.usage r hx
  have hne : b.own (b.focus (P.f d)) ≠ b.own v := by rw [ou,ov]; exact ne
  have ht : b.Two (b.focus (P.f d)) (b.back (P.f d)) := b.focus_two _
  have tr := r.transfer adj xu yv ru rv hne ht
  rcases (P.witness _ hx.1 ns).witness ns with ⟨m,_⟩ | ⟨q,pq,oq⟩
  · exact False.elim (tr.1 m)
  · have qc := (tr.2 q pq).trans ov
    exact ⟨oq.symm.trans qc,q,_,qc,(b.back_own _).trans (P.own _ hx.1),r.link_sym pq⟩

theorem independent (r : b.Rules) {x y : V} (ha : b.Adj x y)
    (hx : P.Block x) (hy : P.Block y) : False := by
  obtain ⟨c,sx⟩ := hx
  obtain ⟨d,sy⟩ := hy
  obtain ⟨sc,xu,ou,ru⟩ := P.usage r sx
  obtain ⟨sd,yv,ov,rv⟩ := P.usage r sy
  have ne := P.diff r sx sy (b.adj_own ha) (b.adj_diff ha)
  exact P.separate c d sx.1 sy.1 sc sd ne (P.force r ha sx yv ov rv ne).1
    (P.force r (b.adj_sym ha) sy xu ou ru ne.symm).1

/-- A block next to either endpoint of a request forces that request to
come from the top type. Its sender must be linked to the requester. -/
theorem requester (r : b.Rules) {x y : V} {c d : C} (ha : b.Adj x y)
    (sx : P.Sends d x) (de : b.Defer c) (ey : b.Exclusive c y) :
    b.Partner c d := by
  obtain ⟨v,yv,ov⟩ := ey.2.1
  obtain ⟨_,xu,_,ru⟩ := P.usage r sx
  have rv := (r.adj_types ha xu yv).symm.trans ru
  have ne : d ≠ c := fun he => de.2.1 (he ▸ sx.1)
  exact (P.force r ha sx yv ov rv ne).2

theorem flank (r : b.Rules) (R : b.Requests) {e : V} (ban : R.Ban e)
    (hl : P.Block (b.prev e)) (hr : P.Block (b.next (b.next e))) : False := by
  obtain ⟨c,de,x,y,_⟩ := R.ends ban
  obtain ⟨d,sd⟩ := hl
  obtain ⟨a,sa⟩ := hr
  have ne : b.prev e ≠ b.next (b.next e) := by
    intro h
    obtain ⟨z,ez,_⟩ := x.2.1
    exact r.len3 (.inr ⟨z,ez⟩) ((congrArg b.next h).symm.trans (b.np _))
  have diff := P.diff r sd sa (by simp) ne
  obtain ⟨p,q,op,oq,pq⟩ := P.requester r (b.adj_prev _) sd de x
  obtain ⟨u,v,ou,ov,uv⟩ := P.requester r (b.adj_sym (b.adj_next _)) sa de y
  have pm : p ≠ u := by
    intro he
    subst u
    exact diff (oq.symm.trans ((congrArg b.own (r.link_fun pq uv)).trans ov))
  have multi : b.Multi c := ⟨p,u,op,ou,⟨q,pq⟩,⟨v,uv⟩,pm⟩
  have nm : ¬b.HasMark c := fun h => de.2.1 (.inl ⟨h,op ▸ r.link_top pq⟩)
  exact de.2.1 (.inr ⟨de.1,nm,multi⟩)

end Policy
end Selection.Board
end

/- 25. Selection/Sparse.lean -/
section
/-!
Choose all sparse edges. The induction chooses edges in increasing rank.
The forbidden-position argument is uniform, also for top cycles with at
most one link. A triple center poses no exception.
-/
namespace Selection.Board

variable {V C : Type} {b : Board V C}

namespace Policy
variable (P : b.Policy) (R : b.Requests)

def Bad (x : V) := b.Linked x ∨ b.Down x ∨ P.Block x

theorem bad_shared {x : V} (h : P.Bad x) : b.Linked x ∨ b.Shared x := by
  rcases h with h | ⟨y,h,_⟩ | ⟨_,_,y,_,h⟩
  · exact .inl h
  · exact .inr ⟨y,h⟩
  · exact .inr ⟨y,h⟩

theorem adj_block (r : b.Rules) {x y u : V} (ha : b.Adj x y)
    (bad : P.Bad x) (yu : b.meet y u) (h : b.rk y < b.rk u) : P.Block x := by
  have hf := b.separated_types r (b.adj_sym ha) yu h
  exact (bad.resolve_left hf.2).resolve_left hf.1

theorem bad_independent (r : b.Rules) {c : C} (s : ¬ b.Dense c) (nf : ¬ b.Forced c)
    (nd : ¬ b.Defer c) : b.Independent c P.Bad := by
  intro x y ox ha bx by'
  have oy := (b.adj_own ha).symm.trans ox
  have multi : ¬b.Multi c := by
    intro h
    have copy := h
    obtain ⟨u,v,hu,_,⟨j,t⟩,_⟩ := copy
    have nm : ¬b.HasMark c := fun m => nf (.inl ⟨m,hu ▸ r.link_top t⟩)
    exact nf (.inr ⟨s,nm,h⟩)
  have dn : ¬b.DownPair c := fun h => nd ⟨s,nf,h⟩
  by_cases lx : b.Linked x
  · have ly := (P.bad_shared by').resolve_right (r.link_adj ha lx)
    exact multi ⟨x,y,ox,oy,lx,ly,b.adj_diff ha⟩
  by_cases ly : b.Linked y
  · exact r.link_adj (b.adj_sym ha) ly ((P.bad_shared bx).resolve_left lx)
  by_cases bl : P.Block x
  · obtain ⟨u,xu,hi⟩ := P.up r bl
    exact P.independent r ha bl (P.adj_block r (b.adj_sym ha) by' xu hi)
  by_cases br : P.Block y
  · obtain ⟨v,yv,hi⟩ := P.up r br
    exact P.independent r ha (P.adj_block r ha bx yv hi) br
  have dx := (bx.resolve_left lx).resolve_right bl
  have dy := (by'.resolve_left ly).resolve_right br
  rcases ha with h | h
  · exact dn ⟨x,ox,dx,h.symm ▸ dy⟩
  · exact dn ⟨y,oy,dy,h.symm ▸ dx⟩

/-- Marks of lower ranks are additional blocked positions. Their two
neighbors are clean, so they neither break independence nor flank a ban. -/
def Avoid (x : V) := P.Bad x ∨ b.mark x

theorem clean_not_avoid {x : V} (h : b.Clean x) : ¬ P.Avoid x := by
  rintro (bad | m)
  · exact (P.bad_shared bad).elim h.1 h.2.2
  · exact h.2.1 m

theorem avoid_adj (r : b.Rules) {x y u : V} (ha : b.Adj x y)
    (bad : P.Avoid x) (yu : b.meet y u) (h : b.rk y < b.rk u) : P.Block x :=
  P.adj_block r ha (bad.resolve_right (fun mk => (r.mark_adj ha mk).2.2 ⟨u,yu⟩)) yu h

theorem available (r : b.Rules) {c : C} (s : ¬ b.Dense c) (nf : ¬ b.Forced c)
    (nd : ¬ b.Defer c) :
    ∃ e, b.own e = c ∧ (∀ x, b.Hit e x → ¬ P.Avoid x) ∧ ¬R.Ban e := by
  have ind : b.Independent c P.Avoid := by
    intro x y hx ha ax ay'
    by_cases m : b.mark x
    · exact P.clean_not_avoid (r.mark_adj ha m) ay'
    by_cases n : b.mark y
    · exact P.clean_not_avoid (r.mark_adj (b.adj_sym ha) n) ax
    exact P.bad_independent r s nf nd hx ha (ax.resolve_right m) (ay'.resolve_right n)
  apply b.free_edge c P.Avoid R.Ban ind (fun _ _ => R.matching)
  intro e _ ban hl hr
  obtain ⟨_,_,a,b',_⟩ := R.ends ban
  obtain ⟨u,eu,hu⟩ := b.upward a
  obtain ⟨v,ev,hv⟩ := b.upward b'
  exact P.flank r R ban (P.avoid_adj r (b.adj_prev _) hl eu hu)
    (P.avoid_adj r (b.adj_sym (b.adj_next _)) hr ev hv)

/-- Against lower choices g, e is admissible on c. -/
def Good (g : C → V) (c : C) (e : V) :=
  b.own e = c ∧ b.Clear e ∧ ¬R.Ban e ∧
    ((b.Forced c ∧ e = P.f c) ∨
      (¬b.Forced c ∧ b.Plain e ∧ ∀ x y, b.Hit e x → b.meet x y →
        ¬ P.Block x ∧ (b.rk y < b.rank c → ¬ b.Hit (g (b.own y)) y)))

/-- An additional requirement can be imposed independently on the
fixed choices, on responses and on the choices without a shared run. -/
structure Limits (Q : V → Prop) : Prop where
  fixed : ∀ c, b.Forced c → Q (P.f c)
  supported : ∀ e, b.Defer (b.own e) → b.Supported e → Q e
  other : ∀ c, ¬ b.Dense c → ¬ b.Forced c → ¬ b.Defer c →
    ∃ e, b.own e = c ∧ (∀ x, b.Hit e x → ¬ P.Avoid x) ∧ ¬R.Ban e ∧ Q e

theorem choose (r : b.Rules) {Q : V → Prop} (safe : P.Limits R Q)
    (g : C → V) {c : C} (s : ¬ b.Dense c)
    (lower : ∀ d, b.rank d < b.rank c → ¬ R.Ban (g d)) : ∃ e, P.Good R g c e ∧ Q e := by
  by_cases fc : b.Forced c
  · refine ⟨P.f c,⟨P.own _ fc,P.clear _ fc,R.no_ban ?_,.inl ⟨fc,rfl⟩⟩,safe.fixed _ fc⟩
    intro x y hx _ h
    have top : b.rk x = 2 := by simp [rk,b.hit_own hx,P.own c fc,b.forced_top r fc]
    have bound : b.rk y ≤ 2 := b.bound _
    omega
  by_cases de : b.Defer c
  · have allowed : ∀ u v, R.req c = some (u,v) →
        ¬ (b.Hit (g (b.own u)) u ∧ b.Hit (g (b.own u)) v) := by
      intro u v h both
      exact lower _ (R.info h).2.2.2.1.1 ⟨c,u,v,h,both⟩
    obtain ⟨e,oe,pl,sup,lo⟩ := (R.definedAt c de).respond g allowed
    refine ⟨e,⟨oe,fun _ h => (pl _ h).2,R.no_ban ?_,.inr ⟨fc,pl,?_⟩⟩,safe.supported e (oe.symm ▸ de) sup⟩
    · intro x y hx xy hi
      have h1 := (lo _ _ hx xy).1
      have h2 : b.rk x = b.rank c := congrArg b.rank ((b.hit_own hx).trans oe)
      omega
    · intro x y hx xy
      refine ⟨?_,fun _ => (lo _ _ hx xy).2⟩
      intro block
      obtain ⟨u,xu,hi⟩ := P.up r block
      have h1 : b.rk x = b.rank c := congrArg b.rank ((b.hit_own hx).trans oe)
      have h2 := (lo _ _ hx xu).1
      omega
  · obtain ⟨e,oe,free,nb,safeE⟩ := safe.other _ s fc de
    have cl : b.Clear e := fun x h m => free x h (.inr m)
    refine ⟨e,⟨oe,cl,nb,.inr ⟨fc,fun x h => ⟨fun l => free x h (.inl (.inl l)),cl x h⟩,?_⟩⟩,safeE⟩
    intro x y hx xy
    refine ⟨fun h => free _ hx (.inl (.inr (.inr h))),?_⟩
    intro h
    have h1 : b.rk x = b.rank c := congrArg b.rank ((b.hit_own hx).trans oe)
    exact False.elim (free _ hx (.inl (.inr (.inl ⟨y,xy,h1.symm ▸ h⟩))))

theorem extend {g f : C → V} {c : C} {e : V} (good : P.Good R g c e)
    (eq : ∀ d, b.rank d < b.rank c → f d = g d) : P.Good R f c e := by
  obtain ⟨oe,cl,nb,h⟩ := good
  refine ⟨oe,cl,nb,?_⟩
  rcases h with a | ⟨nf,pl,u⟩
  · exact .inl a
  · right
    refine ⟨nf,pl,?_⟩
    intro x y hx xy
    refine ⟨(u _ _ hx xy).1,?_⟩
    intro lo
    rw [eq _ lo]
    exact (u _ _ hx xy).2 lo

def Through (n : Nat) (g : C → V) := ∀ c, b.rank c < n → ¬b.Dense c → P.Good R g c (g c)

theorem stages_with (r : b.Rules) {Q : V → Prop} (safe : P.Limits R Q) (n : Nat) :
    ∃ g, ∀ c, b.rank c < n → ¬b.Dense c → P.Good R g c (g c) ∧ Q (g c) := by
  classical
  induction n with
  | zero =>
    exact ⟨b.base,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨g,ok⟩ := ih
    have supply : ∀ c, ∃ e, (b.rank c < n → e = g c) ∧
        (b.rank c < n+1 → ¬b.Dense c → P.Good R g c e ∧ Q e) := by
      intro c
      by_cases h : b.rank c < n
      · exact ⟨g c,fun _ => rfl,fun _ => ok c h⟩
      by_cases ready : b.rank c < n+1 ∧ ¬b.Dense c
      · have low : ∀ d, b.rank d < b.rank c → ¬R.Ban (g d) := by
          intro d lt
          have dn := ready.1
          have ub := b.bound c
          have sd : ¬b.Dense d := fun hd =>
            (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt ub)) (b.dense_info r hd).1
          exact (ok _ (by omega) sd).1.2.2.1
        obtain ⟨e,he⟩ := P.choose R r safe g ready.2 low
        exact ⟨e,fun h' => False.elim (h h'),fun _ _ => he⟩
      · exact ⟨g c,fun _ => rfl,fun hc sc => False.elim (ready ⟨hc,sc⟩)⟩
    let f := fun c => Classical.choose (supply c)
    have spec := fun c => Classical.choose_spec (supply c)
    refine ⟨f,?_⟩
    intro c hc sc
    obtain ⟨hc',safeE⟩ := (spec c).2 hc sc
    exact ⟨P.extend R hc' (fun d lt => (spec d).1 (by omega)),safeE⟩

theorem stages (r : b.Rules) (n : Nat) : ∃ g, P.Through R n g := by
  have safe : P.Limits R (fun _ => True) := by
    refine ⟨fun _ _ => trivial,fun _ _ _ => trivial,?_⟩
    intro c s nf nd
    obtain ⟨e,oe,av,nb⟩ := P.available R r s nf nd
    exact ⟨e,oe,av,nb,trivial⟩
  obtain ⟨g,ok⟩ := P.stages_with R r safe n
  exact ⟨g,fun c hc sc => (ok c hc sc).1⟩

end Policy
end Selection.Board
end

/- 26. Selection/Finish.lean -/
section
/-! Assemble the choices and check all possible conflicts. -/
namespace Selection.Board

variable {V C : Type} {b : Board V C}

/-- No link from a selected endpoint reaches a lower bound violation on
its partner. This is directional, so both directions must be checked. -/
def LinkSafe (b : Board V C) (g : C → V) (e : V) :=
  ∀ x y, b.Hit e x → b.link x y → ¬ b.Near (g (b.own y)) y

def CenterSafe (b : Board V C) (g : C → V) (e : V) :=
  ∀ x y, b.Hit e x → b.meet x y → ¬ b.Hit (g (b.own y)) y

structure SparseSolution (b : Board V C) (g : C → V) : Prop where
  correct : ∀ c, ¬b.Dense c → b.own (g c) = c ∧ b.Clear (g c)
  link : ∀ c, ¬b.Dense c → ∀ x y, b.Hit (g c) x → b.link x y →
    ¬b.Dense (b.own y) ∧ ¬b.Near (g (b.own y)) y
  center : ∀ c, ¬b.Dense c → b.CenterSafe g (g c)

namespace Policy
variable (P : b.Policy) (R : b.Requests)

theorem upper {g : C → V} {c d : C} {x y : V} (hx : b.Hit (g c) x) (xy : b.meet x y)
    (hy : b.Hit (g d) y) (lo : b.rk y < b.rank c)
    (gc : P.Good R g c (g c)) (gd : P.Good R g d (g d)) (r : b.Rules) : False := by
  have oy := (b.hit_own hy).trans gd.1
  rcases gc.2.2.2 with ⟨fc,ec⟩ | ⟨_,_,ok⟩
  · have bl : P.Block y := ⟨c,fc,x,ec ▸ hx,r.meet_sym xy⟩
    rcases gd.2.2.2 with ⟨fd,_⟩ | ⟨_,_,ok⟩
    · have ry : b.rk y = 2 := by simp [rk,oy,b.forced_top r fd]
      have ub := b.bound c
      omega
    · exact (ok _ _ hy (r.meet_sym xy)).1 bl
  · have no := (ok _ _ hx xy).2 lo
    rw [oy] at no
    exact no hy

theorem sparse (r : b.Rules) {g : C → V} (ok : P.Through R 3 g) :
    b.SparseSolution g := by
  have good : ∀ c, ¬b.Dense c → P.Good R g c (g c) :=
    fun c => ok c (Nat.lt_succ_of_le (b.bound c))
  have ac : ∀ c, b.Forced c → g c = P.f c := by
    intro c fc
    rcases (good c (b.forced_sparse r fc)).2.2.2 with h | h
    · exact h.2
    · exact False.elim (h.1 fc)
  refine ⟨fun c s => ⟨(good c s).1,(good c s).2.1⟩,?_,?_⟩
  · intro c s x y hx xy
    rcases (good c s).2.2.2 with ⟨fc,ec⟩ | ⟨_,pl,_⟩
    · rw [ec] at hx
      rcases P.safe c fc with pl | guard
      · exact False.elim ((pl x hx).1 ⟨y,xy⟩)
      · obtain ⟨fd,safe⟩ := guard x y (.inl hx) xy
        rw [ac _ fd]
        exact ⟨b.forced_sparse r fd,safe hx⟩
    · exact False.elim ((pl x hx).1 ⟨y,xy⟩)
  · intro c s x y hx xy hy
    have sd : ¬ b.Dense (b.own y) := fun h =>
      ((b.dense_info r h).2.1 y rfl).1 ⟨x,r.meet_sym xy⟩
    have gc := good c s
    have gd := good _ sd
    have ox : b.rk x = b.rank c := congrArg b.rank ((b.hit_own hx).trans gc.1)
    have ne := r.meet_diff xy
    by_cases lo : b.rk y < b.rank c
    · exact P.upper R hx xy hy lo gc gd r
    · exact P.upper R hy (r.meet_sym xy) hx
        (show b.rk x < b.rk y by omega) gd gc r

end Policy

variable (b)

theorem sparse_solution (r : b.Rules) : ∃ g, b.SparseSolution g := by
  obtain ⟨P⟩ := b.fixed r
  obtain ⟨R⟩ := b.requests r
  obtain ⟨g,h⟩ := P.stages R r 3
  exact ⟨g,P.sparse R r h⟩

/-- Pull the two outer neighbors back across the link matching. -/
theorem pullback (r : b.Rules) (u v : V) :
    Small (fun x => ∃ y, b.link x y ∧ (y = u ∨ y = v)) := by
  rintro x y z ⟨a,xa,ha⟩ ⟨d,yd,hd⟩ ⟨f,zf,hf⟩
  have h : a = d ∨ a = f ∨ d = f := by grind
  rcases h with h | h | h
  · subst d
    exact .inl (r.link_fun (r.link_sym xa) (r.link_sym yd))
  · subst f
    exact .inr (.inl (r.link_fun (r.link_sym xa) (r.link_sym zf)))
  · subst f
    exact .inr (.inr (r.link_fun (r.link_sym yd) (r.link_sym zf)))

theorem attach_dense (r : b.Rules) {g : C → V} (s : b.SparseSolution g) {c : C}
    (hd : b.Dense c) (work : ¬b.SetAside c) :
    ∃ e, b.own e = c ∧ ∀ x y, b.Hit e x → b.link x y →
      ¬b.Dense (b.own y) ∧ ¬b.Near (g (b.own y)) y := by
  obtain ⟨d,part,targ⟩ := (b.dense_info r hd).2.2
  have sd : ¬ b.Dense d := fun h => work ⟨hd,d,part,h⟩
  obtain ⟨e,oe,avoid⟩ := b.avoid_two r c _
    (b.pullback r (b.prev (g d)) (b.next (b.next (g d))))
    (fun _ h => .inl ⟨h.choose,h.choose_spec.1⟩)
  refine ⟨e,oe,?_⟩
  intro x y hx xy
  have ox := (b.hit_own hx).trans oe
  rw [targ x y ox xy]
  refine ⟨sd,?_⟩
  intro hnear
  rcases hnear with h | h
  · exact (s.link d sd _ _ h (r.link_sym xy)).1 (ox.symm ▸ hd)
  · exact avoid x hx ⟨y,xy,h⟩

structure Solution (f : C → V) : Prop where
  correct : ∀ c, ¬b.SetAside c → b.own (f c) = c ∧ b.Clear (f c)
  safe : ∀ c, ¬b.SetAside c → b.LinkSafe f (f c) ∧ b.CenterSafe f (f c)

theorem assemble (r : b.Rules) {g : C → V} (s : b.SparseSolution g) :
    ∃ f, b.Solution f ∧ ∀ c, ¬ b.Dense c → f c = g c := by
  have aux : ∀ c, ∃ e, (¬b.Dense c → e = g c) ∧
      (¬b.SetAside c → b.own e = c ∧ b.Clear e ∧ ∀ x y, b.Hit e x → b.link x y →
        ¬b.Dense (b.own y) ∧ ¬b.Near (g (b.own y)) y) := by
    intro c
    by_cases hd : b.Dense c
    · by_cases work : ¬b.SetAside c
      · obtain ⟨e,oe,link⟩ := b.attach_dense r s hd work
        exact ⟨e,fun h => False.elim (h hd),fun _ => ⟨oe,
          fun x hx => ((b.dense_info r hd).2.1 x ((b.hit_own hx).trans oe)).2,link⟩⟩
      · exact ⟨g c,fun _ => rfl,fun h => False.elim (work h)⟩
    · exact ⟨g c,fun _ => rfl,fun _ =>
        ⟨(s.correct c hd).1,(s.correct c hd).2,s.link c hd⟩⟩
  let f := fun c => Classical.choose (aux c)
  have spec := fun c => Classical.choose_spec (aux c)
  have same : ∀ c, ¬b.Dense c → f c = g c := fun c => (spec c).1
  refine ⟨f,⟨fun c w => ⟨((spec c).2 w).1,((spec c).2 w).2.1⟩,?_⟩,same⟩
  intro c wc
  obtain ⟨oe,_,safe⟩ := (spec c).2 wc
  constructor
  · intro x y hx xy
    obtain ⟨sy,h⟩ := safe _ _ hx xy
    rw [same _ sy]
    exact h
  · intro x y hx xy
    have sc : ¬b.Dense c := fun hd =>
      ((b.dense_info r hd).2.1 x ((b.hit_own hx).trans oe)).1 ⟨y,xy⟩
    have sy : ¬b.Dense (b.own y) := fun hd =>
      ((b.dense_info r hd).2.1 y rfl).1 ⟨x,r.meet_sym xy⟩
    rw [same c sc] at hx
    rw [same _ sy]
    exact s.center c sc x y hx xy

theorem select (r : b.Rules) :
    ∃ f : C → V, (∀ c, ¬b.SetAside c → b.own (f c) = c ∧ b.Clear (f c)) ∧
    ∀ c d, ¬b.SetAside c → ¬b.SetAside d → ¬ b.Conflict (f c) (f d) := by
  obtain ⟨g,s⟩ := b.sparse_solution r
  obtain ⟨f,sol,_⟩ := b.assemble r s
  refine ⟨f,sol.correct,?_⟩
  intro c d wc wd h
  rcases h with ⟨x,y,hx,xy,hy⟩ | ⟨x,y,hx,xy,hy⟩ | ⟨x,y,hx,xy,hy⟩
  · have no := (sol.safe c wc).1 _ _ hx xy
    rw [(b.near_own hy).trans (sol.correct d wd).1] at no
    exact no hy
  · have no := (sol.safe d wd).1 _ _ hx xy
    rw [(b.near_own hy).trans (sol.correct c wc).1] at no
    exact no hy
  · have no := (sol.safe c wc).2 _ _ hx xy
    rw [(b.hit_own hy).trans (sol.correct d wd).1] at no
    exact no hy

#print axioms select
end Selection.Board
end

/- 27. Network/Layout.lean -/
section
/-!
Interpret positions of the selection theorem as actual vertices of the
disjoint rings of a high family.
-/
namespace Network.Net.Family

open Selection
variable {V E C : Type} {G : Net V E} {S : G.State C} (A : Family S)

abbrev Slot := Σ i, (A.ring i).Pos
def node (p : A.Slot) := (A.ring p.1).v p.2
noncomputable def out (p : A.Slot) := (A.ring p.1).out p.2
def next (p : A.Slot) : A.Slot := ⟨p.1,(A.ring p.1).next p.2⟩
def prev (p : A.Slot) : A.Slot := ⟨p.1,(A.ring p.1).prev p.2⟩
def arc (p : A.Slot) := (A.ring p.1).arc p.2

theorem on_node (p : A.Slot) : (A.ring p.1).On (A.node p) := ⟨p.2,rfl⟩
theorem node_inj : Function.Injective A.node := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  have ij : i = j := A.owner (k := i) (l := j) (A.on_node ⟨i,p⟩)
    (show (A.ring j).On (A.node ⟨i,p⟩) from ⟨q,h.symm⟩)
  subst j
  exact congrArg (Sigma.mk i) ((A.ring i).inj h)

theorem has_arc (p : A.Slot) : (A.ring p.1).Has (A.arc p) := ⟨p.2,rfl⟩
theorem on_side (p : A.Slot) : (A.ring p.1).Side (A.node p) (A.node (A.next p)) :=
  (A.ring p.1).side p.2
theorem on_arm (p : A.Slot) : (A.ring p.1).Arm (A.node p) (A.out p) :=
  (A.ring p.1).arm p.2
theorem join (p : A.Slot) : G.Join (A.node p) (A.arc p) (A.node (A.next p)) :=
  (A.ring p.1).join p.2

@[simp] theorem np (p : A.Slot) : A.next (A.prev p) = p := by
  cases p
  simp [next,prev]
@[simp] theorem pn (p : A.Slot) : A.prev (A.next p) = p := by
  cases p
  simp [next,prev]

theorem walk_on (k : C) (i : (A.ring k).Pos) (n : Nat) :
    walk A.next n ⟨k,i⟩ = ⟨k,walk (A.ring k).next n i⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih]; rfl

theorem nx2 (p : A.Slot) : A.next (A.next p) ≠ p := by
  rintro h
  exact (A.ring p.1).nx2 p.2 (eq_of_heq (Sigma.mk.inj h).2)

theorem apart (p : A.Slot) :
    (A.ring p.1).Apart (A.node p) (A.node (A.next (A.next p))) :=
  ⟨fun h => A.nx2 p (A.node_inj h.symm),_,A.on_side p,A.on_side (A.next p)⟩

variable {A}

noncomputable def board (_long : A.Long) : Board A.Slot C where
  own := Sigma.fst
  rank k := (A.hue k).rank
  bound k := (A.hue k).bound
  point k := ⟨⟨k,(A.ring k).first⟩,rfl⟩
  next := A.next
  prev := A.prev
  pn := A.pn
  np := A.np
  onext _ := rfl
  orbit := by
    rintro ⟨k,i⟩ ⟨l,j⟩ h
    change k = l at h
    subst l
    obtain ⟨n,hn⟩ := (A.ring k).orbit i j
    exact ⟨n,by rw [A.walk_on,hn]⟩
  odd := by
    rintro ⟨k,i⟩
    obtain ⟨n,hn⟩ := (A.ring k).odd
    exact ⟨n,by rw [A.walk_on,←hn,(A.ring k).period]⟩
  len1 p := fun h => (A.on_side p).ne (congrArg A.node h.symm)
  len2 := A.nx2
  link p q := p.1 ≠ q.1 ∧ A.out p = A.node q
  meet p q := A.node p ≠ A.node q ∧ A.out p = A.out q
  mark p := G.Leaf (A.out p)

namespace Long
variable (L : A.Long) {p q u v : A.Slot}

noncomputable abbrev layout := board L

theorem link_arm (h : L.layout.link p q) : (A.ring p.1).Arm (A.node p) (A.node q) :=
  (show A.out p = A.node q from h.2) ▸ A.on_arm p

theorem link_rev (h : L.layout.link p q) : L.layout.link q p :=
  ⟨h.1.symm,(A.on_arm q).unique (A.other_arm (L.link_arm h) (A.on_node q))⟩

theorem direct (h : L.layout.link p q) : A.Direct p.1 (A.node p) q.1 :=
  ⟨h.1,A.node q,L.link_arm h,A.on_node q⟩

theorem shared (h : L.layout.meet p q) : A.Shared p.1 (A.node p) q.1 :=
  ⟨A.out p,A.node q,A.on_arm p,(show A.out p = A.out q from h.2).symm ▸ A.on_arm q,h.1⟩

theorem marked (h : L.layout.mark p) : A.Mark p.1 (A.node p) :=
  ⟨A.out p,A.on_arm p,h⟩

theorem adj (h : L.layout.Adj p q) : p.1 = q.1 ∧
    (A.ring p.1).Side (A.node p) (A.node q) := by
  rcases h with rfl | rfl
  · exact ⟨rfl,A.on_side _⟩
  · exact ⟨rfl,(A.on_side _).rev⟩

theorem two (h : L.layout.Two p q) : p.1 = q.1 ∧
    (A.ring p.1).Apart (A.node p) (A.node q) := by
  rcases h with rfl | rfl
  · exact ⟨rfl,A.apart _⟩
  · exact ⟨rfl,(A.apart _).rev⟩

theorem clean_next (adj : L.layout.Adj p q) (m : L.layout.mark p) :
    L.layout.Clean q := by
  obtain ⟨eq,s⟩ := L.adj adj
  have mark := L.marked m
  refine ⟨?_,?_,?_⟩
  · rintro ⟨u,h⟩
    exact mark.no_direct s (eq.symm ▸ L.direct h)
  · intro h
    exact mark.no_mark s (eq.symm ▸ L.marked h)
  · rintro ⟨u,h⟩
    exact mark.no_shared s (eq.symm ▸ L.shared h)

theorem clean_two (two : L.layout.Two p q) (m : L.layout.mark p) :
    ¬ L.layout.Linked q ∧ ¬ L.layout.mark q := by
  obtain ⟨eq,s⟩ := L.two two
  have mark := L.marked m
  constructor
  · rintro ⟨u,h⟩
    exact mark.two_direct s (eq.symm ▸ L.direct h)
  · intro h
    exact mark.no_two s (eq.symm ▸ L.marked h)

theorem transfer_rule (h : L.layout.Adj p q) (pu : L.layout.meet p u)
    (qv : L.layout.meet q v) (ne : u.1 ≠ v.1) {w : A.Slot} (uw : L.layout.Two u w) :
    ¬ L.layout.mark w ∧ ∀ z, L.layout.link w z → w.1 = u.1 ∧ z.1 = v.1 := by
  obtain ⟨eq,s⟩ := L.adj h
  obtain ⟨eo,ap⟩ := L.two uw
  have hu : (A.ring u.1).Arm (A.node u) (A.out p) :=
    (show A.out p = A.out u from pu.2).symm ▸ A.on_arm u
  have tr := transfer s (A.on_arm p) hu pu.1
    (show A.Shared p.1 (A.node q) v.1 from eq.symm ▸ L.shared qv) ne ap
  exact ⟨fun m => tr.1 (eo.symm ▸ L.marked m),
    fun _ l => ⟨eo.symm,tr.2 _ (eo.symm ▸ L.direct l)⟩⟩

theorem rules (opt : A.High) : L.layout.Rules := by
  constructor
  · exact fun h => L.link_rev h
  · exact fun h h' => A.node_inj (h.2.symm.trans h'.2)
  · exact fun h => h.1
  · intro p q h
    change (A.hue p.1).rank = 2
    rw [opt.direct (L.direct h)]
    rfl
  · intro p h eq
    have touch : A.Interacts p.1 := by
      rcases h with ⟨q,h⟩|⟨q,h⟩
      · exact ⟨_,_,.inl (L.direct h)⟩
      · exact ⟨_,_,.inr (L.shared h)⟩
    exact (A.ring p.1).nx3 (L _ touch) p.2 (eq_of_heq (Sigma.mk.inj eq).2)
  · exact fun h => ⟨h.1.symm,h.2.symm⟩
  · exact fun h eq => (L.shared h).hue (Hue.inj eq)
  · exact fun h h' ne => ⟨fun eq => ne (A.node_inj eq),h.2.trans h'.2⟩
  · rintro p ⟨q,h⟩
    exact ⟨fun ⟨_,l⟩ => (L.shared h).not_direct (L.direct l),
      fun m => (L.shared h).not_mark (L.marked m)⟩
  · exact fun m ⟨_,h⟩ => (L.marked m).not_direct (L.direct h)
  · exact fun h m => L.clean_next h m
  · exact fun h m => L.clean_two h m
  · rintro x y h ⟨_,l⟩ ⟨_,m⟩
    obtain ⟨eq,s⟩ := L.adj h
    exact (L.direct l).no_shared s (eq.symm ▸ L.shared m)
  · intro x y u v h l m
    rcases h with h | h
    · obtain ⟨eq,s⟩ := L.adj h
      exact (L.direct l).same_adj s (eq.symm ▸ L.direct m)
    · obtain ⟨eq,s⟩ := L.two h
      exact (L.direct l).same_two s (eq.symm ▸ L.direct m)
  · intro x y u v h p q
    obtain ⟨eq,s⟩ := L.adj h
    exact congrArg Hue.rank ((L.shared p).same_adj s (eq.symm ▸ L.shared q))
  · intro x y u v h p q low
    obtain ⟨eq,s⟩ := L.adj h
    exact opt.run L s (L.shared p) (eq.symm ▸ L.shared q) low
  · intro x y u v w h p q _ _ ne t
    have rule := L.transfer_rule h p q ne t
    exact ⟨rule.1,fun _ l => (rule.2 _ l).2⟩

#print axioms rules
end Long
end Network.Net.Family
end

/- 28. Network/Distance.lean -/
section
/-! Check the whole-graph distance test on the assigned cycle edges. -/
namespace Network.Net

variable {V E C : Type} {G : Net V E} {S T : G.State C}
  {x y z : V} {e d : E}

theorem Adj.rev (h : G.Adj x y) : G.Adj y x := by
  obtain ⟨e,j⟩ := h
  exact ⟨e,j.rev⟩

theorem Close.rev (h : G.Close x y) : G.Close y x := by
  rcases h with eq | h | ⟨z,a,b⟩
  · exact .inl eq.symm
  · exact .inr (.inl h.rev)
  · exact .inr (.inr ⟨z,b.rev,a.rev⟩)

def SafeEdge (G : Net V E) (e : E) :=
  ∀ x, G.I x e → ¬G.Leaf x ∧ ¬G.Marked x

def Far (G : Net V E) (e d : E) := ∀ x, G.I x e → ∀ y, G.I y d → ¬G.Close x y

theorem Far.rev (h : G.Far e d) : G.Far d e := fun x ix y iy t => h y iy x ix t.rev

namespace Family
variable (A : Family S)

theorem neighbors (p : A.Slot) (h : G.Adj (A.node p) z) :
    z = A.node (A.prev p) ∨ z = A.node (A.next p) ∨ z = A.out p := by
  obtain ⟨e,j⟩ := h
  rcases ((A.ring p.1).star p.2).all _ j.left with rfl | rfl | rfl
  · exact .inl (((A.ring p.1).incoming p.2).unique j)
  · exact .inr (.inl ((A.join p).unique j))
  · exact .inr (.inr (((A.ring p.1).outer p.2).unique j))

theorem direct_edge {p q : A.Slot} (diff : p.1 ≠ q.1)
    (h : G.Adj (A.node p) (A.node q)) : A.out p = A.node q := by
  rcases A.neighbors p h with he | he | he
  · have own := congrArg Sigma.fst (A.node_inj he).symm
    exact False.elim (diff own)
  · have own := congrArg Sigma.fst (A.node_inj he).symm
    exact False.elim (diff own)
  · exact he.symm

variable {A}
namespace Long
variable (L : A.Long) {p q s t : A.Slot}

theorem hit (i : G.I x (A.arc s)) : ∃ p, L.layout.Hit s p ∧ A.node p = x := by
  rcases (A.join s).all i with he | he
  · exact ⟨s,L.layout.left _,he.symm⟩
  · exact ⟨A.next s,L.layout.right _,he.symm⟩

theorem safe (cl : L.layout.Clear s) : G.SafeEdge (A.arc s) := by
  intro x i
  obtain ⟨p,h,rfl⟩ := L.hit i
  refine ⟨(A.ring p.1).on_not_leaf (A.on_node p),?_⟩
  rintro ⟨z,hz,leaf⟩
  rcases A.neighbors p hz with rfl | rfl | rfl
  · exact (A.ring _).on_not_leaf (A.on_node (A.prev p)) leaf
  · exact (A.ring _).on_not_leaf (A.on_node (A.next p)) leaf
  · exact cl _ h leaf

theorem near (h : L.layout.Hit s p) :
    L.layout.Near s (A.prev p) ∧ L.layout.Near s (A.next p) := by
  change p = s ∨ p = A.next s at h
  rcases h with rfl | rfl
  · exact ⟨.inr (.inl rfl),.inl (.inr rfl)⟩
  · rw [A.pn]
    exact ⟨.inl (.inl rfl),.inr (.inr rfl)⟩

theorem neighbor_or_arm (h : L.layout.Hit s p) (i : G.Adj (A.node p) z) :
    (∃ u : A.Slot, u.1 = s.1 ∧ L.layout.Near s u ∧ A.node u = z) ∨ A.out p = z := by
  have op : p.1 = s.1 := L.layout.hit_own h
  rcases A.neighbors p i with he | he | he
  · exact .inl ⟨A.prev p,op,(L.near h).1,he.symm⟩
  · exact .inl ⟨A.next p,op,(L.near h).2,he.symm⟩
  · exact .inr he.symm

theorem conflict (diff : s.1 ≠ t.1) (hp : L.layout.Hit s p)
    (hq : L.layout.Hit t q) (h : G.Close (A.node p) (A.node q)) :
    L.layout.Conflict s t := by
  have op : p.1 = s.1 := L.layout.hit_own hp
  have oq : q.1 = t.1 := L.layout.hit_own hq
  have pq : p.1 ≠ q.1 := fun he => diff (op.symm.trans (he.trans oq))
  rcases h with eq | adj | ⟨z,a,b⟩
  · exact False.elim (pq (congrArg Sigma.fst (A.node_inj eq)))
  · exact .inl ⟨p,q,hp,⟨pq,A.direct_edge pq adj⟩,.inl hq⟩
  · rcases L.neighbor_or_arm hp a with ⟨u,ou,hu,rfl⟩ | arm
    · have qu : q.1 ≠ u.1 := fun he => diff (ou.symm.trans (he.symm.trans oq))
      exact .inr (.inl ⟨q,u,hq,⟨qu,A.direct_edge qu b.rev⟩,hu⟩)
    rcases L.neighbor_or_arm hq b.rev with ⟨u,ou,hu,rfl⟩ | arm'
    · have pu : p.1 ≠ u.1 := fun he => diff (op.symm.trans (he.trans ou))
      exact .inl ⟨p,u,hp,⟨pu,arm⟩,hu⟩
    · exact .inr (.inr ⟨p,q,hp,⟨fun he => pq (congrArg Sigma.fst (A.node_inj he)),
        arm.trans arm'.symm⟩,hq⟩)

theorem far (diff : s.1 ≠ t.1) (good : ¬ L.layout.Conflict s t) :
    G.Far (A.arc s) (A.arc t) := by
  intro x ix y iy
  obtain ⟨p,hp,rfl⟩ := L.hit ix
  obtain ⟨q,hq,rfl⟩ := L.hit iy
  exact fun h => good (L.conflict diff hp hq h)

end Long

/-- Simultaneously assign all the requested cycle arcs. -/
theorem place (A : Family S) (F : C → E) (tasks : C → Prop)
    (choice : ∀ k, tasks k → (A.ring k).Has (F k)) (L : List C) :
    ∃ T : G.State C, A.Prepared T ∧ ∀ k ∈ L, tasks k → T.hole k = F k := by
  induction L with
  | nil => exact ⟨S,A.initial,fun k h => False.elim (List.not_mem_nil h)⟩
  | cons k L ih =>
    obtain ⟨T,pt,done⟩ := ih
    by_cases h : tasks k
    · obtain ⟨i,eq⟩ := choice _ h
      obtain ⟨U,pu,placed,rest,_⟩ := pt.rotate k i
      refine ⟨U,pu,?_⟩
      intro l hl tl
      by_cases he : l = k
      · subst l
        exact placed.trans eq
      · exact (rest l he).trans (done l ((List.mem_cons.mp hl).resolve_left he) tl)
    · refine ⟨T,pt,?_⟩
      intro l hl tl
      rcases List.mem_cons.mp hl with rfl | mem
      · exact False.elim (h tl)
      · exact done _ mem tl

namespace Long
variable (L : A.Long)

/-- The graph-level conclusion prior to the isolated-pairs calculation. -/
theorem selected (high : A.High) (indices : List C) (cover : ∀ k, k ∈ indices) :
    ∃ T : G.State C, A.Prepared T ∧
      (∀ k, ¬L.layout.SetAside k → G.SafeEdge (T.hole k)) ∧
      ∀ k l, k ≠ l → ¬L.layout.SetAside k → ¬L.layout.SetAside l →
        G.Far (T.hole k) (T.hole l) := by
  obtain ⟨f,ok,good⟩ := L.layout.select (L.rules high)
  have own : ∀ k, ¬L.layout.SetAside k → (f k).1 = k := fun k h => (ok k h).1
  let F := fun k => A.arc (f k)
  have has : ∀ k, ¬L.layout.SetAside k → (A.ring k).Has (F k) := by
    intro k h
    have ha := A.has_arc (f k)
    rw [own k h] at ha
    exact ha
  obtain ⟨T,pt,done⟩ := A.place F _ has indices
  refine ⟨T,pt,?_,?_⟩
  · intro k work
    rw [done k (cover k) work]
    exact L.safe (ok k work).2
  · intro k l ne wk wl
    rw [done k (cover k) wk,done l (cover l) wl]
    exact L.far (by rw [own k wk,own l wl]; exact ne) (good k l wk wl)

/-- In the absence of dense pairs all graph-level requirements follow. -/
theorem no_dense_pairs (high : A.High) (indices : List C) (cover : ∀ k, k ∈ indices)
    (no : ∀ k, ¬L.layout.SetAside k) : ∃ T : G.State C, G.Packing T.f := by
  obtain ⟨T,_,safe,far⟩ := L.selected high indices cover
  refine ⟨T,T.proper,?_⟩
  intro e he x ix
  obtain ⟨k,rfl⟩ := T.covers _ he
  have hx := safe k (no k) x ix
  refine ⟨hx.1,hx.2,?_⟩
  intro d hd ne
  obtain ⟨l,rfl⟩ := T.covers _ hd
  exact far k l (fun h => ne (congrArg T.hole h)) (no k) (no l) x ix

#print axioms selected
#print axioms no_dense_pairs
end Long
end Family
end Network.Net
end

/- 29. Network/Finite.lean -/
section
/-!
Counting defects. A catalog lists every label once. The same edge
catalog can be used before and after a reduction, since unused labels
are free to have an ordinary color.
-/
namespace Network

structure Catalog (α : Type) where
  all : List α
  nodup : all.Nodup
  mem : ∀ a, a ∈ all

namespace Lists
variable {α : Type}

theorem size {l m : List α} (nd : l.Nodup) (sub : l ⊆ m) :
    l.length ≤ m.length ∧ (m.length ≤ l.length → m.Nodup ∧ m ⊆ l) := by
  classical
  induction m generalizing l with
  | nil =>
    have h : l = [] := by
      cases l with
      | nil => rfl
      | cons x t => exact False.elim (List.not_mem_nil (sub (List.mem_cons.mpr (.inl rfl))))
    simp [h]
  | cons x t ih =>
    by_cases h : x ∈ l
    · have s : l.erase x ⊆ t := by
        intro v hv
        have ne : v ≠ x := fun eq => nd.not_mem_erase (eq ▸ hv : x ∈ l.erase x)
        exact (List.mem_cons.mp (sub (List.mem_of_mem_erase hv))).resolve_left ne
      obtain ⟨small,eq⟩ := ih (nd.erase x) s
      have pos := List.length_pos_of_mem h
      have len := List.length_erase_of_mem h
      rw [List.length_cons]
      refine ⟨by omega,?_⟩
      intro le
      obtain ⟨un,inside⟩ := eq (by omega)
      refine ⟨List.nodup_cons.mpr ⟨fun ht => nd.not_mem_erase (inside ht),un⟩,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h
      · exact List.mem_of_mem_erase (inside hv)
    · have s : l ⊆ t := by
        intro v hv
        exact (List.mem_cons.mp (sub hv)).resolve_left (fun eq => h (eq ▸ hv))
      have bound := (ih nd s).1
      rw [List.length_cons]
      exact ⟨by omega,fun _ => False.elim (by omega)⟩

theorem strict {l m : List α} (nd : l.Nodup) (sub : l ⊆ m)
    {x : α} (h : x ∈ m) (notin : x ∉ l) : l.length < m.length := by
  have s := size nd sub
  exact Nat.lt_of_not_ge (fun le => notin ((s.2 le).2 h))

theorem ofFn_inj {n : Nat} {f : Fin n → α} (nd : (List.ofFn f).Nodup) :
    Function.Injective f := by
  have neq : ∀ i j : Fin n, i.val < j.val → f i ≠ f j := by
    intro i j lt
    have hi : i.val < (List.ofFn f).length := by simp
    have hj : j.val < (List.ofFn f).length := by simp
    change List.Pairwise (· ≠ ·) (List.ofFn f) at nd
    have hh := (List.pairwise_iff_getElem.mp nd) _ _ hi hj lt
    simpa using hh
  intro i j he
  apply Fin.ext
  have ni : ¬i.val < j.val := fun h => neq i j h he
  have nj : ¬j.val < i.val := fun h => neq j i h he.symm
  omega

end Lists

def Catalog.fin (n : Nat) : Catalog (Fin n) where
  all := List.ofFn id
  nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp
    omega
  mem := fun a => List.mem_ofFn.mpr ⟨a,rfl⟩

namespace Catalog
variable {E : Type} (M : Catalog E)

def blanks (f : Paint E) := M.all.filter fun e => decide (f e = none)
def cost (f : Paint E) := (M.blanks f).length

@[simp] theorem blank {f : Paint E} {e : E} : e ∈ M.blanks f ↔ f e = none := by
  simp [blanks,M.mem]

theorem nodup_blanks (f : Paint E) : (M.blanks f).Nodup :=
  M.nodup.sublist List.filter_sublist

/-- A list of newly allowed defects replaces a duplicate-free list of
old ones. The payment list may include a surviving defect. -/
theorem budget {f g : Paint E} (lost added : List E)
    (nd : lost.Nodup) (old : ∀ e ∈ lost, f e = none)
    (sub : ∀ e, g e = none → e ∈ added ∨ f e = none ∧ e ∉ lost) :
    M.cost g + lost.length ≤ M.cost f + added.length := by
  classical
  let rest := (M.blanks g).filter fun e => decide (e ∉ added)
  have good : ∀ e ∈ rest, f e = none ∧ e ∉ lost := by
    intro e h
    obtain ⟨m,no⟩ := List.mem_filter.mp h
    exact (sub _ (M.blank.mp m)).resolve_left (of_decide_eq_true no)
  have s : M.blanks g ⊆ added ++ rest := by
    intro e h
    by_cases a : e ∈ added
    · exact List.mem_append.mpr (.inl a)
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨h,decide_eq_true a⟩))
  have s' : lost ++ rest ⊆ M.blanks f := by
    intro e h
    apply M.blank.mpr
    rcases List.mem_append.mp h with m | m
    · exact old _ m
    · exact (good _ m).1
  have nd' : (lost ++ rest).Nodup := by
    refine List.nodup_append.mpr ⟨nd,(M.nodup_blanks g).sublist List.filter_sublist,?_⟩
    intro x hx y hy he
    exact (good y hy).2 (he ▸ hx)
  have hg := (Lists.size (M.nodup_blanks g) s).1
  have hf := (Lists.size nd' s').1
  rw [List.length_append] at hg hf
  unfold cost
  omega

end Catalog

namespace Net
variable {V E : Type} (G : Net V E) (M : Catalog E)

def Minimum (f : Paint E) := G.Proper f ∧ ∀ g, G.Proper g → M.cost f ≤ M.cost g

def Solved := ∀ f, G.Proper f → ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f

theorem minimum : ∃ f, G.Minimum M f := by
  have empty : G.Proper (fun _ => none) := by
    intro x e d a _ _ h; contradiction
  obtain ⟨⟨f,p⟩,m⟩ := minimize (fun g : {h // G.Proper h} => M.cost g.val) ⟨_,empty⟩
  exact ⟨f,p,fun g pg => m ⟨g,pg⟩⟩

variable {G M} {f : Paint E}

theorem Minimum.exact (h : G.Minimum M f) : G.Exact (Fin (M.cost f)) := by
  intro g t pg cov
  have sub : M.blanks g ⊆ List.ofFn t := fun _ m => List.mem_ofFn.mpr (cov _ (M.blank.mp m))
  have small : (List.ofFn t).length ≤ (M.blanks g).length := by
    rw [List.length_ofFn]
    exact h.2 _ pg
  obtain ⟨nd,fromt⟩ := (Lists.size (M.nodup_blanks g) sub).2 small
  exact ⟨fun i => M.blank.mp (fromt (List.mem_ofFn.mpr ⟨i,rfl⟩)),Lists.ofFn_inj nd⟩

def Minimum.state (h : G.Minimum M f) : G.State (Fin (M.cost f)) where
  f := f
  hole := (M.blanks f).get
  opt := h.exact
  proper := h.1
  covers _ he := List.mem_iff_get.mp (M.blank.mpr he)

theorem State.cost_le {n : Nat} (T : G.State (Fin n)) (M : Catalog E) : M.cost T.f ≤ n := by
  have sub : M.blanks T.f ⊆ List.ofFn T.hole :=
    fun _ m => List.mem_ofFn.mpr (T.covers _ (M.blank.mp m))
  simpa [Catalog.cost] using (Lists.size (M.nodup_blanks _) sub).1

theorem Minimum.best (h : G.Minimum M f) :
    ∃ (S : G.State (Fin (M.cost f))) (A : Family S), A.High ∧ G.Pinned f S.f :=
  Family.best h.state (Catalog.fin _).all (Catalog.fin _).mem

theorem Minimum.finish {g : Paint E} (h : G.Minimum M f) (pg : G.Packing g)
    (cost : M.cost g ≤ M.cost f) : G.Solved M :=
  fun u pu => ⟨g,pg,Nat.le_trans cost (h.2 u pu)⟩

theorem Minimum.sparse (h : G.Minimum M f) {S : G.State (Fin (M.cost f))} {A : Family S}
    (hi : A.High) (long : A.Long) (work : ∀ k, ¬long.layout.SetAside k) : G.Solved M := by
  obtain ⟨T,pack⟩ := long.no_dense_pairs hi (Catalog.fin _).all (Catalog.fin _).mem work
  exact h.finish pack (T.cost_le M)

#print axioms Minimum.sparse
end Net
end Network
end

/- 30. Network/Six.lean -/
section
/-! The six-edge interchange excludes two consecutive contacts whose
images are consecutive on the other defect cycle. This extra local
rule needs neither a type order nor lower bounds on cycle lengths. -/
namespace Network.Net
open Hue
variable {V E C : Type} {G : Net V E} {S T : G.State C} {f : Paint E}
    {x y z w u v r s : V} {i j d e h m : E} {a b : Hue} {k l : C}

theorem Closed.hexagon (pf : G.Proper f)
    (xz : G.Join x i z) (zu : G.Join z j u) (uv : G.Join u d v)
    (vw : G.Join v e w) (wy : G.Join w h y) (yx : G.Join y m x)
    (ci : f i = some a) (cj : f j = some b) (cd : f d = some a)
    (ce : f e = some b) (ch : f h = some a) (cm : f m = some b) :
    G.Closed f a b (Six x z u v w y) := by
  intro p q hp step
  unfold Six at *
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · have := step.two pf xz ci yx.rev cm
    grind
  · have := step.two pf xz.rev ci zu cj
    grind
  · have := step.two pf uv cd zu.rev cj
    grind
  · have := step.two pf uv.rev cd vw ce
    grind
  · have := step.two pf wy ch vw.rev ce
    grind
  · have := step.two pf wy.rev ch yx cm
    grind

theorem Ring.Side.other {R : G.Ring} (p : R.Side x y) : ∃ r, R.Side x r ∧ r ≠ y := by
  obtain ⟨t,rfl⟩ := p.onL
  by_cases ne : R.v (R.next t) = y
  · subst y
    refine ⟨R.v (R.prev t),⟨_, R.incoming t,_,rfl⟩,?_⟩
    intro h
    exact R.nx2 t (by simpa using (congrArg R.next (R.inj h)).symm)
  · exact ⟨_,R.side t,ne⟩

/-- After the interchange, the spoke is colored with a color
still missing at the other end of the defect. It is now a side. -/
theorem Runs.follows {R : G.Ring} (run : Runs R S.f (S.hole k) a)
    (gap : G.Join x (S.hole k) r) (miss : G.Missing S.f r b)
    (j : G.Join x e z) (f : S.f e = some b) : R.On z := by
  have s := run.gap_side gap
  apply (Ring.to_side run s.onL j _).onR
  intro eq
  have ab := Option.some.inj (eq.symm.trans f)
  exact not_missing.mpr (run.type_used s.onR) (ab.symm ▸ miss)

namespace Family
variable {A : Family S}

/-- A pair of shared centers between different cycles cannot be
consecutive along both of them. -/
theorem six_cycle (xy : (A.ring k).Side x y) (uv : (A.ring l).Side u v)
    (xz : (A.ring k).Arm x z) (uz : (A.ring l).Arm u z)
    (yw : (A.ring k).Arm y w) (vw : (A.ring l).Arm v w) (kl : k ≠ l) : False := by
  have no : ∀ p, (A.ring k).On p → (A.ring l).On p → False :=
    fun _ h j => kl (A.owner h j)
  have xu : x ≠ u := fun eq => no _ xy.onL (eq.symm ▸ uv.onL)
  have yv : y ≠ v := fun eq => no _ xy.onR (eq.symm ▸ uv.onR)
  have oz := A.shared_out xz uz xu
  have ow := A.shared_out yw vw yv
  have ab := A.diff_type xz uz xu
  obtain ⟨r,xr,ry⟩ := xy.other
  obtain ⟨s,us,sv⟩ := uv.other
  obtain ⟨W,pw,jr',mx',mr',_⟩ := A.initial.at_edge k xr (complete ab).flip
  obtain ⟨T,pt,js,mu,ms,off⟩ := pw.at_edge l us (complete ab.symm).flip
  have jr : G.Join x (T.hole k) r := by
    rw [off.hole k kl]
    exact jr'
  have mx := off.missing kl xr.onL mx'
  have mr := off.missing kl xr.onR mr'
  obtain ⟨i,ai⟩ := xz.adj
  obtain ⟨j,aj⟩ := uz.adj
  obtain ⟨e,ae⟩ := vw.adj
  obtain ⟨h,ah⟩ := yw.adj
  obtain ⟨m,am,hm⟩ := xy
  obtain ⟨d,ad,hd⟩ := uv
  have cy := xr.rev.neighbor y ry (pt.runs k) jr.rev (complete ab) mx
    (show (A.ring k).Side x y from ⟨m,am,hm⟩) am
  have cv := us.rev.neighbor v sv (pt.runs l) js.rev (complete ab.symm) mu
    (show (A.ring l).Side u v from ⟨d,ad,hd⟩) ad
  have ci := xz.hue (pt.runs k) ai
  have cj := uz.hue (pt.runs l) aj
  have cl := Closed.hexagon T.proper ai aj.rev ad ae ah.rev am.rev ci cj cv
    (vw.hue (pt.runs l) ae) (yw.hue (pt.runs k) ah) cy
  have nr : ¬ Six x z u v w y r := by
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact xr.ne rfl
    · exact oz k xr.onR
    · exact no _ xr.onR us.onL
    · exact no _ xr.onR vw.1
    · exact ow k xr.onR
    · exact ry rfl
  have ns : ¬ Six x z u v w y s := by
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact no _ xr.onL us.onR
    · exact oz l us.onR
    · exact us.ne rfl
    · exact sv rfl
    · exact ow l us.onR
    · exact no _ yw.1 us.onR
  obtain ⟨B⟩ := (T.change cl).family
  apply kl
  apply B.owner (x := z)
  · apply (B.runs k).follows (b := A.hue l) jr
      (mr.transport (fun _ h => State.change_off cl h nr)) ai
    rw [State.change_at cl ai.left (.inl rfl),ci]
    simp
  · apply (B.runs l).follows (b := A.hue k) js
      (ms.transport (fun _ h => State.change_off cl h ns)) aj
    rw [State.change_at cl aj.left (.inr (.inr (.inl rfl))),cj]
    simp

#print axioms six_cycle
end Family
end Network.Net
end

/- 31. Network/RootSpacing.lean -/
section
/-! A mark can be switched twice to create a new link at a center two
steps away. The proof works in every minimum coloring. -/
namespace Network.Net.Family
open Hue
variable {V E C : Type} {G : Net V E} {S : G.State C}
    {A : Family S} {k l : C} {x p d w r : V}

/-- A position two steps from a mark cannot share a center with a
position two steps from any mark or link. -/
theorem Mark.center_two (h : A.Mark k x) (xp : (A.ring k).Apart x p)
    (pw : (A.ring k).Arm p w) (dw : (A.ring l).Arm d w) (pd : p ≠ d)
    (far : (A.ring l).Apart d r) :
    ¬ A.Mark l r ∧ ∀ n, ¬ A.Direct l r n := by
  have types := complete (A.diff_type pw dw pd)
  have kl := A.diff_cycle pw dw pd
  obtain ⟨ne,y,xy,yp⟩ := xp
  obtain ⟨T,B,t,b,fix,_⟩ := h.turn xy types.2.1
  have second : B.hue k ≠ A.hue l := by rw [t.hue]; exact types.2.2.symm
  obtain ⟨U,D,u,_,keep,_⟩ := b.turn t.side second
  have stable : ∀ i, i ≠ k → A.Stable D i := by
    intro i diff
    exact ⟨(keep i diff).1.trans (fix i diff).1,(keep i diff).2.trans (fix i diff).2⟩
  have onP := (u.across p (t.bend p ne yp)).onR
  have same := stable l kl.symm
  have old : (D.ring l).Arm d w := by rw [same.1]; exact dw
  have hit : (D.ring k).On w := by
    obtain ⟨e,j⟩ := pw.adj
    by_cases c : (D.ring k).Has e
    · exact (D.ring k).has_on c j.right
    have arm : (D.ring k).Arm p w := ⟨onP,e,j,c⟩
    exact False.elim (D.diff_type arm old pd (u.hue.trans same.2.symm))
  have link : D.Direct l d k := ⟨kl.symm,w,old,hit⟩
  have apart : (D.ring l).Apart d r := by rw [same.1]; exact far
  constructor
  · rintro ⟨z,a,leaf⟩
    have m : D.Mark l r := ⟨z,by rw [same.1]; exact a,leaf⟩
    exact m.two_direct apart.rev link
  · intro n direct
    have nk : n ≠ k := fun eq => types.1 ((congrArg A.hue eq.symm).trans direct.hue.symm)
    obtain ⟨ln,z,a,v⟩ := direct
    have m : D.Direct l r n := ⟨ln,z,by rw [same.1]; exact a,
      by rw [(stable n nk).1]; exact v⟩
    exact nk (m.same_two apart.rev link)

#print axioms Mark.center_two
end Network.Net.Family
end

/- 32. Network/RootRank.lean -/
section
/-! Maximize the type rank subject to all specified leaf colors.
An interchange at a center preserves the maximum. -/
namespace Network.Net
open Hue
variable {V E C : Type} {G : Net V E} {S T : G.State C} {f : Paint E}
    {x y z w : V} {e d : E} {a b : Hue} {k l : C}

structure Pendant (G : Net V E) (x : V) (e : E) : Prop where
  tip : ∃ z, G.Join x e z ∧ G.Leaf z

theorem Pendant.ordinary (h : G.Pendant x e) (S : G.State C) :
    ∃ b, S.f e = some b := by
  obtain ⟨z,j,leaf⟩ := h.tip
  cases col : S.f e with
  | none => exact False.elim (S.not_leaf col j.right leaf)
  | some b => exact ⟨_,rfl⟩

theorem Pendant.arm (h : G.Pendant x e) {R : G.Ring} (ox : R.On x) :
    ∃ z, G.Join x e z ∧ R.Arm x z ∧ G.Leaf z := by
  obtain ⟨z,j,leaf⟩ := h.tip
  exact ⟨z,j,⟨ox,_,j,fun a => R.on_not_leaf (R.has_on a j.right) leaf⟩,leaf⟩

namespace Family
variable {A : Family S} {B : Family T} {H : Catalog C}

private theorem penalty_one (L : List C) (nd : L.Nodup) (mem : k ∈ L)
    (A : Family S) (B : Family T)
    (same : ∀ i ∈ L, i ≠ k → B.hue i = A.hue i) :
    A.penalty L + (A.hue k).rank = B.penalty L + (B.hue k).rank := by
  induction L with
  | nil => simp at mem
  | cons i t ih =>
    obtain ⟨abs,dis⟩ := List.nodup_cons.mp nd
    rw [penalty,penalty]
    by_cases eq : i = k
    · subst i
      have uniform : ∀ a ∈ t, B.hue a = A.hue a :=
        fun a ha => same a (List.mem_cons_of_mem _ ha) (fun eq => abs (eq ▸ ha))
      have drop : ∀ D : List C, (∀ a ∈ D, B.hue a = A.hue a) → A.penalty D = B.penalty D := by
        intro D
        induction D with
        | nil => simp [penalty]
        | cons j v rec =>
          intro h
          rw [penalty,penalty,h _ (by simp),rec (fun _ ha => h _ (List.mem_cons_of_mem _ ha))]
      rw [drop t uniform]
      have := (A.hue k).bound
      have := (B.hue k).bound
      omega
    have h := ih dis ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))
      (fun a u => same a (List.mem_cons_of_mem _ u))
    rw [same i (by simp) eq]
    omega

def Leading (A : Family S) (H : Catalog C) :=
  ∀ (T : G.State C) (B : Family T), G.Pinned S.f T.f →
    A.penalty H.all ≤ B.penalty H.all

theorem leading (H : Catalog C) (S : G.State C) :
    ∃ (T : G.State C) (B : Family T), B.Leading H ∧ G.Pinned S.f T.f := by
  obtain ⟨A⟩ := S.family
  let Candidates := {p : (Σ U : G.State C, Family U) // G.Pinned S.f p.1.f}
  let cost : Candidates → Nat := fun p => p.val.2.penalty H.all
  obtain ⟨⟨⟨U,B⟩,pin⟩,opt⟩ := minimize cost ⟨⟨S,A⟩,Pinned.refl G S.f⟩
  exact ⟨U,B,fun T D keep => opt ⟨⟨T,D⟩,pin.trans keep⟩,pin⟩

theorem Leading.high (opt : A.Leading H) : A.High := by
  intro T B pin improve i
  exact (monotone improve H.all).2 (opt T B pin) i (H.mem i)

theorem Leading.exchange (opt : A.Leading H) (pin : G.Pinned S.f T.f)
    (ne : k ≠ l) (a : B.hue k = A.hue l) (b : B.hue l = A.hue k)
    (same : ∀ i, i ≠ k → i ≠ l → B.hue i = A.hue i) : B.Leading H := by
  suffices eq : A.penalty H.all = B.penalty H.all by
    intro U D q
    exact eq ▸ opt U D (pin.trans q)
  have both : ∀ L : List C, L.Nodup → k ∈ L → l ∈ L → A.penalty L = B.penalty L := by
    intro L
    induction L with
    | nil => simp
    | cons i t ih =>
      intro nd km lm
      obtain ⟨abs,dis⟩ := List.nodup_cons.mp nd
      rw [penalty,penalty]
      by_cases ik : i = k
      · subst i
        have h := penalty_one t dis ((List.mem_cons.mp lm).resolve_left ne.symm)
          A B (fun j u jl => same j (fun eq => abs (eq ▸ u)) jl)
        rw [b] at h
        rw [a]
        have := (A.hue k).bound
        have := (A.hue l).bound
        omega
      have tk := (List.mem_cons.mp km).resolve_left (Ne.symm ik)
      by_cases il : i = l
      · subst i
        have h := penalty_one t dis tk A B
          (fun j u jk => same j jk (fun eq => abs (eq ▸ u)))
        rw [a] at h
        rw [b]
        have := (A.hue k).bound
        have := (A.hue l).bound
        omega
      rw [same i ik il,ih dis tk ((List.mem_cons.mp lm).resolve_left (Ne.symm il))]
  exact both _ H.nodup (H.mem k) (H.mem l)

#print axioms Leading.exchange
end Family
end Network.Net
end

/- 33. Network/Restricted.lean -/
section
/-! Constraints on a position whose spoke leads to a root outside the
rings. The path through the root to its pendant edge offers its color. -/
namespace Network.Net.Family
open Hue
variable {V E C : Type} {G : Net V E} {S T : G.State C} {A : Family S}
    {H : Catalog C} {x z g y v : V} {e i : E} {b c : Hue} {k l : C}

structure Restricted (A : Family S) (x : V) (e : E) (b : Hue) (k : C) (g : V) : Prop where
  root : G.Pendant x e
  out : A.Outside x
  col : S.f e = some b
  arm : (A.ring k).Arm g x

namespace Restricted

theorem diff (h : A.Restricted x e b k g) : A.hue k ≠ b := by
  obtain ⟨z,j,l⟩ := h.root.tip
  obtain ⟨i,r⟩ := h.arm.adj
  apply S.proper.diff r.right j.left _ (h.arm.hue (A.runs k) r) h.col
  intro eq
  subst i
  exact h.arm.not_leaf (r.rev.unique j ▸ l)

theorem path (h : A.Restricted x e b k g) (j : G.Join x e z) (l : G.Leaf z)
    (pt : A.Prepared T) (m : G.Missing T.f g b) :
    G.Closed T.f (A.hue k) b (fun p => p = g ∨ p = x ∨ p = z) := by
  obtain ⟨i,r⟩ := h.arm.adj
  have col := (pt.pinned j.right l).trans h.col
  exact Closed.pair T.proper r j (h.arm.hue (pt.runs k) r) col m (l.miss j.right col h.diff.symm)

/-- An offer at the neighboring position can use just one color, even
though its original path need not include a second ring. -/
theorem offer (h : A.Restricted x e b k g) (s : (A.ring k).Side g y)
    {I : C → Prop} (o : A.Offer I k y c) (ne : A.hue k ≠ c) : b = c := by
  apply Classical.byContradiction
  intro bc
  obtain ⟨z,j,l⟩ := h.root.tip
  obtain ⟨no,Q,qy,zone,prep⟩ := o
  obtain ⟨W,pw,jw,mg,my,_⟩ := A.initial.at_edge k s (show Tri (A.hue k) b c from ⟨h.diff,ne,bc⟩)
  obtain ⟨T,pt,loc,cl⟩ := prep W pw
  have gap : G.Join g (T.hole k) y := by rw [loc.hole k no]; exact jw
  have mg' := mg.transport (loc.same g s.onL no)
  have my' := my.transport (loc.same y s.onR no)
  apply T.two_changes gap mg' my' (h.path j l pt mg') (cl my') (.inl rfl) qy
  rintro t (rfl|rfl|rfl) q
  · exact Zone.sep (I := fun _ => False) (.inl rfl) (zone _ q) s id no (fun _ a => a.elim)
  · exact Zone.sep (I := fun _ => False) (.inr (.inl ⟨h.out,h.arm⟩))
      (zone _ q) s id no (fun _ a => a.elim)
  · rcases zone _ q with eq | ⟨_,t⟩ | ⟨u,_,on'⟩
    · exact (A.ring k).on_not_leaf s.onR (eq ▸ l)
    · obtain ⟨d,ad⟩ := t.adj
      obtain rfl := l d e ad.right j.right
      exact h.out k (ad.rev.unique j.rev ▸ s.onR)
    · exact A.leaf_out l _ on'

theorem plain (h : A.Restricted x e b k g) (s : (A.ring k).Side g y) :
    ¬ A.Mark k y ∧ ∀ l, ¬ A.Direct k y l := by
  have tr := complete h.diff
  exact ⟨fun m => tr.2.2 (h.offer s (m.offer tr.2.1) tr.2.1),
    fun _ d => tr.2.2 (h.offer s (d.offer tr.2.1) tr.2.1)⟩

#print axioms plain
end Restricted
end Network.Net.Family
end

/- 34. Network/RootTie.lean -/
section
/-! An ordinary interchange at a center brings the specified vertex
onto a cycle without changing any reserved color or the rank sum. -/
namespace Network.Net.Family
open Hue
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S}
    {H : Catalog C} {x g y : V} {e : E} {b : Hue} {k l : C}

def Settled (A : Family S) (x : V) :=
  (∃ k, (A.ring k).On x ∧ A.hue k = Z) ∨
  (A.Outside x ∧ ∀ k g y l, (A.ring k).Arm g x → (A.ring k).Side g y → ¬ A.Shared k y l)


theorem settle (H : Catalog C) (h : G.Pendant x e) (S : G.State C)
    (leafColor : S.f e = some Z) :
    ∃ (T : G.State C) (B : Family T), B.High ∧ G.Pinned S.f T.f ∧ B.Settled x := by
  obtain ⟨T,B,opt,pin⟩ := leading H S
  obtain ⟨z,j,lz⟩ := h.tip
  have col := (pin j.right lz).trans leafColor
  by_cases ox : B.Outside x
  · by_cases bad : ∃ k g y l, (B.ring k).Arm g x ∧ (B.ring k).Side g y ∧ B.Shared k y l
    · obtain ⟨k,g,y,l,arm,s,p⟩ := bad
      have r : B.Restricted x e Z k g := ⟨h,ox,col,arm⟩
      have low := r.offer s p.offer p.hue
      obtain ⟨U,D,t,a,keep,fix⟩ := p.turn s.rev
      have best := opt.exchange keep.pin p.diff t.hue a (fun _ u v => (fix _ u v).2)
      exact ⟨U,D,best.high,pin.trans keep.pin,
        .inl ⟨k,(t.across _ arm).onR,t.hue.trans low.symm⟩⟩
    exact ⟨T,B,opt.high,pin,.inr ⟨ox,fun i p q m a s t => bad ⟨i,p,q,m,a,s,t⟩⟩⟩
  have existsRing : ∃ i, (B.ring i).On x :=
    Classical.byContradiction fun bad => ox (fun i oi => bad ⟨i,oi⟩)
  obtain ⟨i,oi⟩ := existsRing
  obtain ⟨_,r,arm,_⟩ := h.arm oi
  have hz : B.hue i = Z := by
    have t := arm.hue (B.runs i) r
    exact Option.some.inj (t.symm.trans col)
  exact ⟨T,B,opt.high,pin,.inl ⟨i,oi,hz⟩⟩

#print axioms settle
end Network.Net.Family
end

/- 35. Network/Contract.lean -/
section
/-!
Contraction of a region to a vertex with three arms. A triangle keeps
three original boundary edges. A two-terminal region instead keeps two
boundary edges and one internal label for a new pendant edge. In both
cases every surviving outside incidence is unchanged.
-/
namespace Network.Net
variable {V E : Type} (G : Net V E)

def Live (x : V) := ∃ e, G.I x e
def Connected := ∀ P : V → Prop, (∃ x, G.Live x ∧ P x) →
  (∀ ⦃x y⦄, G.Adj x y → P x → P y) → ∀ x, G.Live x → P x

noncomputable def vertices (N : Catalog V) : List V := by
  classical
  exact N.all.filter fun x => decide (G.Live x)
noncomputable def order (N : Catalog V) := (G.vertices N).length

@[simp] theorem vertices_mem {x : V} {N : Catalog V} :
    x ∈ G.vertices N ↔ G.Live x := by classical simp [vertices,N.mem]

def Interior (R : V → Prop) (e : E) := ∀ x, G.I x e → R x

/-- A three-valent replacement for a region R. An arm whose tip
lies inside R will be a new pendant edge. -/
structure Fan (R : V → Prop) where
  b : V
  center : R b
  live : ∀ x, R x → G.Live x
  full : ∀ x, R x → ¬G.Leaf x
  arm : E → Prop
  three : ∃ e d s, e ≠ d ∧ e ≠ s ∧ d ≠ s ∧
    ∀ t, arm t ↔ t = e ∨ t = d ∨ t = s
  tip : E → V
  other : ∀ ⦃e⦄, arm e → tip e ≠ b
  inj : ∀ ⦃e d⦄, arm e → arm d → tip e = tip d → e = d
  origin : ∀ ⦃e⦄, arm e → ∃ y, R y ∧ G.I y e
  exit : ∀ ⦃x e y⦄, ¬R x → G.I x e → R y → G.I y e → arm e ∧ x = tip e
  enters : ∀ ⦃e⦄, arm e → ¬R (tip e) → G.I (tip e) e

variable {G} {R : V → Prop} {x y z : V} {e d s : E}
namespace Fan
variable (F : G.Fan R)

def inc (x : V) (e : E) :=
  (¬R x ∧ G.I x e) ∨ (F.arm e ∧ (x = F.b ∨ x = F.tip e))

theorem outside (h : ¬R x) : F.inc x e ↔ G.I x e := by
  refine ⟨?_,fun i => .inl ⟨h,i⟩⟩
  rintro (⟨_,i⟩|⟨a,eq|eq⟩)
  · exact i
  · exact False.elim (h (eq.symm ▸ F.center))
  · subst x; exact F.enters a h

theorem at_b : F.inc F.b e ↔ F.arm e := by
  refine ⟨?_,fun a => .inr ⟨a,.inl rfl⟩⟩
  rintro (⟨h,_⟩|⟨a,_⟩)
  · exact False.elim (h F.center)
  · exact a

theorem arm_ends (a : F.arm e) : F.inc x e ↔ x = F.b ∨ x = F.tip e := by
  refine ⟨?_,fun h => .inr ⟨a,h⟩⟩
  rintro (⟨h,i⟩|⟨_,h⟩)
  · obtain ⟨y,r,j⟩ := F.origin a
    exact .inr (F.exit h i r j).2
  · exact h

theorem no_arm (a : ¬F.arm e) (i : F.inc x e) : ¬R x ∧ G.I x e :=
  i.resolve_right (fun h => a h.1)

theorem old_ends (a : ¬F.arm e) (i : F.inc x e) (j : G.I y e) : ¬R y :=
  fun r => a (F.exit (F.no_arm a i).1 (F.no_arm a i).2 r j).1

theorem ends (i : F.inc x e) :
    ∃ y, x ≠ y ∧ F.inc y e ∧ ∀ z, F.inc z e → z = x ∨ z = y := by
  by_cases a : F.arm e
  · rcases (F.arm_ends a).mp i with rfl | rfl
    · exact ⟨_,(F.other a).symm,(F.arm_ends a).mpr (.inr rfl),fun _ => (F.arm_ends a).mp⟩
    · exact ⟨_,F.other a,F.at_b.mpr a,fun _ h => ((F.arm_ends a).mp h).symm⟩
  obtain ⟨y,j⟩ := G.other (F.no_arm a i).2
  exact ⟨y,j.ne,(F.outside (F.old_ends a i j.right)).mpr j.right,
    fun _ k => j.all (F.no_arm a k).2⟩

theorem at_tip (r : R x) (ne : x ≠ F.b) (i : F.inc x e) : F.arm e ∧ x = F.tip e := by
  obtain ⟨a,h⟩ := i.resolve_left (fun t => t.1 r)
  exact ⟨a,h.resolve_left ne⟩

theorem tip_only (r : R x) (ne : x ≠ F.b) (i : F.inc x e) (j : F.inc x d) : e = d := by
  obtain ⟨a,he⟩ := F.at_tip r ne i
  obtain ⟨b,hd⟩ := F.at_tip r ne j
  exact F.inj a b (he.symm.trans hd)

theorem simple (ne : x ≠ y) (i : F.inc x e) (j : F.inc y e)
    (k : F.inc x d) (l : F.inc y d) : e = d := by
  by_cases hb : x = F.b
  · subst x
    have a := F.at_b.mp i
    have b := F.at_b.mp k
    exact F.inj a b ((((F.arm_ends a).mp j).resolve_left ne.symm).symm.trans
      (((F.arm_ends b).mp l).resolve_left ne.symm))
  by_cases hc : y = F.b
  · subst y
    have a := F.at_b.mp j
    have b := F.at_b.mp l
    exact F.inj a b ((((F.arm_ends a).mp i).resolve_left ne).symm.trans
      (((F.arm_ends b).mp k).resolve_left ne))
  by_cases r : R x
  · exact F.tip_only r hb i k
  by_cases t : R y
  · exact F.tip_only t hc j l
  exact G.simple ne ((F.outside r).mp i) ((F.outside t).mp j)
    ((F.outside r).mp k) ((F.outside t).mp l)

theorem cubic (i : F.inc x e) (j : F.inc x d) (ne : e ≠ d) :
    ∃ s, F.inc x s ∧ e ≠ s ∧ d ≠ s ∧ ∀ t, F.inc x t → t = e ∨ t = d ∨ t = s := by
  by_cases r : R x
  · have eq : x = F.b := Classical.byContradiction fun h => ne (F.tip_only r h i j)
    subst x
    obtain ⟨u,v,w,uv,uw,vw,all⟩ := F.three
    simp only [F.at_b,all] at i j ⊢
    rcases i with rfl | rfl | rfl <;> rcases j with rfl | rfl | rfl <;>
      first | contradiction | (refine ⟨u,?_⟩; grind) | (refine ⟨v,?_⟩; grind) |
        (refine ⟨w,?_⟩; grind)
  simp only [F.outside r] at i j ⊢
  exact G.cubic i j ne

def graph : Net V E where
  I := F.inc
  ends := F.ends
  simple := F.simple
  cubic := F.cubic

theorem hub (a : F.arm e) : F.graph.Join F.b e (F.tip e) :=
  ⟨F.at_b.mpr a,(F.arm_ends a).mpr (.inr rfl),(F.other a).symm⟩

theorem pendant (r : R x) (ne : x ≠ F.b) : F.graph.Leaf x :=
  fun _ _ => F.tip_only r ne

theorem leaf (r : ¬R x) (h : G.Leaf x) : F.graph.Leaf x :=
  fun _ _ i j => h _ _ ((F.outside r).mp i) ((F.outside r).mp j)

theorem smaller (N : Catalog V) (r : R x) (ne : x ≠ F.b)
    (no : ∀ e, F.arm e → x ≠ F.tip e) : F.graph.order N < G.order N := by
  have nd : (F.graph.vertices N).Nodup := by
    classical exact N.nodup.sublist List.filter_sublist
  apply Lists.strict nd _ (G.vertices_mem.mpr (F.live _ r))
  · rw [vertices_mem]
    rintro ⟨e,i⟩
    obtain ⟨a,h⟩ := F.at_tip r ne i
    exact no e a h
  · intro v h
    obtain ⟨e,i⟩ := F.graph.vertices_mem.mp h
    apply G.vertices_mem.mpr
    by_cases t : R v
    · exact F.live _ t
    · exact ⟨e,(F.outside t).mp i⟩

end Fan
end Network.Net
end

/- 36. Network/Project.lean -/
section
/-! Connectedness and endpoint distances through a contraction. -/
namespace Network.Net.Fan
variable {V E : Type} {G : Net V E} {R : V → Prop}
  (F : G.Fan R) {x y z : V} {e d : E}

noncomputable def proj (x : V) : V := by classical exact if R x then F.b else x

theorem pin (h : R x) : F.proj x = F.b := by simp [proj,h]
theorem same (h : ¬R x) : F.proj x = x := by simp [proj,h]

theorem cross (h : R x) (t : ¬R y) (i : G.I x e) (j : G.I y e) :
    F.graph.Join F.b e y := by
  obtain ⟨a,eq⟩ := F.exit t j h i
  rw [eq]
  exact F.hub a

theorem edge (h : ¬G.Interior R e) (i : G.I x e) : F.graph.I (F.proj x) e := by
  by_cases r : R x
  · rw [F.pin r]
    apply F.at_b.mpr
    apply Classical.byContradiction
    exact fun no => h (fun y j => Classical.byContradiction fun t => no (F.exit t j r i).1)
  · rw [F.same r]
    exact (F.outside r).mpr i

theorem proj_adj (a : G.Adj x y) : F.proj x = F.proj y ∨ F.graph.Adj (F.proj x) (F.proj y) := by
  obtain ⟨e,j⟩ := a
  by_cases h : G.Interior R e
  · exact .inl ((F.pin (h _ j.left)).trans (F.pin (h _ j.right)).symm)
  by_cases eq : F.proj x = F.proj y
  · exact .inl eq
  · exact .inr ⟨e,F.edge h j.left,F.edge h j.right,eq⟩

theorem proj_close (h : G.Close x y) : F.graph.Close (F.proj x) (F.proj y) := by
  rcases h with rfl | a | ⟨z,a,b⟩
  · exact .inl rfl
  · exact (F.proj_adj a).imp_right Or.inl
  rcases F.proj_adj a with eq | ha
  · rw [eq]
    exact (F.proj_adj b).imp_right Or.inl
  rcases F.proj_adj b with eq | hb
  · rw [←eq]
    exact .inr (.inl ha)
  exact .inr (.inr ⟨_,ha,hb⟩)

theorem proj_safe (h : ¬G.Interior R e) (se : F.graph.SafeEdge e) : G.SafeEdge e := by
  intro x i
  obtain ⟨nonleaf,nomark⟩ := se _ (F.edge h i)
  constructor
  · by_cases t : R x
    · exact F.full _ t
    · rw [F.same t] at nonleaf
      exact fun l => nonleaf (F.leaf t l)
  · rintro ⟨y,a,hl⟩
    have t : ¬R y := fun r => F.full y r hl
    have hly : F.graph.Leaf (F.proj y) := by rw [F.same t]; exact F.leaf t hl
    rcases F.proj_adj a with eq | ha
    · exact nonleaf (eq.symm ▸ hly)
    · exact nomark ⟨_,ha,hly⟩

theorem proj_far (h : ¬G.Interior R e) (k : ¬G.Interior R d)
    (ff : F.graph.Far e d) : G.Far e d :=
  fun _ i _ j c => ff _ (F.edge h i) _ (F.edge k j) (F.proj_close c)

theorem connected (conn : G.Connected) : F.graph.Connected := by
  intro P start step v hv
  have atCenter : P F.b := by
    obtain ⟨x,⟨e,i⟩,px⟩ := start
    by_cases h : R x
    · by_cases eq : x = F.b
      · exact eq ▸ px
      obtain ⟨a,he⟩ := F.at_tip h eq i
      subst x
      exact step ⟨_,(F.hub a).rev⟩ px
    have reach : ∀ y, G.Live y → P (F.proj y) := by
      refine conn (fun z => P (F.proj z)) ⟨x,⟨e,(F.outside h).mp i⟩,?_⟩ ?_
      · change P (F.proj x)
        rw [F.same h]; exact px
      · intro u w a pu
        rcases F.proj_adj a with eq | hw
        · rw [←eq]; exact pu
        · exact step hw pu
    rw [←F.pin F.center] -- project the old center
    exact reach _ (F.live _ F.center)
  obtain ⟨e,i⟩ := hv
  by_cases h : R v
  · by_cases eq : v = F.b
    · rw [eq]; exact atCenter
    obtain ⟨a,he⟩ := F.at_tip h eq i
    rw [he]
    exact step ⟨_,F.hub a⟩ atCenter
  have reach : ∀ y, G.Live y → P (F.proj y) := by
    refine conn (fun z => P (F.proj z)) ⟨F.b,F.live _ F.center,?_⟩ ?_
    · change P (F.proj F.b)
      rw [F.pin F.center]; exact atCenter
    · intro u w a pu
      rcases F.proj_adj a with eq | hw
      · rw [←eq]; exact pu
      · exact step hw pu
  have old : G.Live v := ⟨e,(F.outside h).mp i⟩
  simpa [F.same h] using reach v old

end Network.Net.Fan
end

/- 37. Network/Glue.lean -/
section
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
end

/- 38. Packing/Data.lean -/
section
-- Generated by src/export_lean.py. The checks are in Certificates.lean.
namespace Packing.Local
abbrev Edge := Nat × Nat
abbrev Graph := List Edge
inductive Action where | ordinary | reduce | pack | P | T deriving DecidableEq, Repr, BEq
abbrev Entry := Graph × Action × List Nat

def witnesses : List (List Entry) := [
  -- 0-142
  [([], .reduce, [1,2,0,3,2,2,0,2,0,1,0,1,2,1])],
  -- 02413
  [([], .P, [0,1,2,3,4,5,6,7,8,9])],
  -- 02415
  [([], .ordinary, [2,0,1,0,1,1,0,2,1,0,1,2,0,1,2,2,2])],
  -- 02513
  [([], .reduce, [3,0,1,0,2,0,1,0,2,1,0,2,1,2,2,2,1]),
   ([(9,11)], .T, [8,9,5,6,7,4,3,2,1,0,11,10])],
  -- 02514
  [([], .ordinary, [2,0,1,0,1,1,0,2,1,0,1,2,0,1,2,2,2])],
  -- 03715
  [([], .pack, [2,1,2,1,0,3,2,1,2,3,1,2,1,2,1,0,0,0,2]),
   ([(7,9)], .pack, [2,1,0,1,0,0,1,2,1,0,1,2,1,2,1,0,3,2,2,3]),
   ([(7,11)], .pack, [0,1,0,1,2,0,1,0,1,2,1,0,1,2,1,2,2,2,0,2]),
   ([(7,13)], .pack, [2,0,1,2,1,1,2,0,2,1,2,1,0,2,0,1,2,0,0,1]),
   ([(9,11)], .pack, [2,1,0,1,0,0,1,2,1,0,1,0,1,2,1,0,2,2,2,2]),
   ([(9,13)], .pack, [2,1,0,2,0,0,2,1,2,0,2,1,0,2,1,0,2,1,1,1]),
   ([(11,13)], .pack, [2,0,2,1,0,2,1,2,3,1,0,2,0,3,1,1,1,0,2,1]),
   ([(7,9),(11,13)], .pack, [2,0,1,0,1,1,0,2,0,1,0,2,0,2,0,1,3,2,2,3,1]),
   ([(7,11),(9,13)], .pack, [1,0,1,0,2,1,0,1,0,2,0,1,0,2,0,2,2,2,1,2,1]),
   ([(7,13),(9,11)], .pack, [2,0,1,0,1,1,0,2,0,1,0,1,0,2,0,1,2,2,2,1,2])],
  -- 0-25-14
  [([], .pack, [1,2,1,3,1,2,0,1,2,1,2,0,1,2,3,0,2,0,1]),
   ([(1,4)], .pack, [1,0,1,0,1,0,2,1,0,1,2,0,1,2,0,2,2,2,1,2]),
   ([(10,13)], .pack, [1,2,0,1,2,1,2,1,2,0,2,1,0,2,0,1,2,0,0,1]),
   ([(1,4),(10,13)], .pack, [1,2,0,1,2,1,2,1,2,0,2,1,0,2,0,1,2,0,0,0,1])],
  -- 0-25164
  [([], .ordinary, [2,1,0,1,0,2,1,1,0,1,2,1,0,2,0,2,2,2,1,0])],
  -- 0241635
  [([], .ordinary, [2,1,0,2,0,1,0,0,2,1,0,1,0,2,1,0,2,1,1,2,2])],
  -- 0246135
  [([], .ordinary, [2,1,0,2,0,1,0,0,2,1,0,1,0,2,1,0,2,1,1,2,2])],
  -- 0247136
  [([], .ordinary, [0,2,1,0,2,0,2,0,2,0,2,1,2,0,1,2,1,1,0,2,1,1,1])],
  -- 0257136
  [([], .ordinary, [0,2,1,0,2,0,2,0,2,0,2,1,2,0,1,2,1,1,0,2,1,1,1])],
  -- 024715836
  [([], .ordinary, [2,0,1,0,1,0,2,0,1,1,0,2,0,1,0,1,0,2,0,1,2,2,2,2,1,1,2])],
  -- 025714836
  [([], .ordinary, [2,0,1,0,1,0,2,0,1,1,0,2,0,1,0,1,0,2,0,1,2,2,2,2,1,1,2])],
  -- 026835174
  [([], .ordinary, [2,1,0,2,0,1,0,1,0,0,1,2,0,1,0,1,0,2,1,0,2,1,1,2,2,2,2])],
  -- 0369147a258
  [([], .ordinary, [2,1,0,1,2,1,0,2,1,0,1,1,2,1,2,1,0,1,0,1,0,2,0,0,2,2,0,0,2,1,0,2,2])]]

def expansions : List (List Nat) := [
  [0,2,3,1,2,2,0,1,0,2,0,2,1,0,1,0,3,2,1,1,0],
  [0,1,2,3,2,0,2,1,1,2,0,2,3,0,1,0,2,1,1,0,0],
  [0,2,1,1,2,3,2,0,2,1,2,1,1,2,3,0,1,0,1,0,0],
  [1,2,3,2,0,1,0,3,2,0,1,2,0,1,2,2,1,1,2,0,0],
  [0,2,1,2,1,0,1,1,2,2,3,1,3,2,0,2,0,1,0,1,0],
  [1,3,2,0,2,1,2,0,2,2,1,1,3,2,0,1,0,1,0,1,0],
  [1,2,3,2,0,0,1,2,3,0,1,0,2,1,2,1,1,2,2,0,0],
  [0,1,2,2,1,0,1,1,2,2,3,0,2,1,1,3,2,0,1,0,0],
  [0,2,1,1,2,0,2,2,1,0,1,2,0,3,0,1,3,2,1,0,0],
  [1,3,2,0,2,1,2,0,2,1,2,0,1,2,1,0,2,3,1,0,0],
  [2,0,3,1,0,0,2,1,2,3,2,0,1,2,1,2,0,1,2,1,0],
  [1,3,0,0,2,2,1,0,1,2,1,3,2,1,0,1,0,2,2,1,0]]
end Packing.Local
end

/- 39. Packing/Dense.lean -/
section
/-!
Finite lemma for the dense-pair argument. Starting at a fixed link, walk
around the first polygon. Slot 0 is unlinked. Slot j+1 maps to position j.
The growing list is stored backwards, including the initial slot 1.
-/
namespace Packing.Dense

abbrev Word := List Nat

def allowed (m x y : Nat) : Bool :=
  if x == 0 || y == 0 then x != y
  else x != y && x+1 != y && y+1 != x && !(x == 1 && y == m || y == 1 && x == m)

/-- First slots of the edges of the second polygon incident at x, as a bit mask. -/
def incident (m x : Nat) : Nat :=
  if x == 0 then 0 else (1 <<< (x-1)) ||| (1 <<< ((x+m-2)%m))

/-- Second-polygon edges meeting x or a neighbor of x. -/
def nearby (m x : Nat) : Nat :=
  if x == 0 then 0 else incident m x ||| (1 <<< (x%m)) ||| (1 <<< ((x+m-3)%m))

/-- Every second-polygon edge is close to the edge at the two middle slots. -/
def blocked (m a b c d : Nat) : Bool :=
  (incident m a ||| nearby m b ||| nearby m c ||| incident m d) == (1 <<< m) - 1

def step (m : Nat) (r : Word) (x : Nat) : Bool :=
  (x == 0 || !r.contains x) &&
  (match r with
  | [] => false
  | a :: _ => allowed m x a) &&
  match r with
  | a :: b :: c :: _ => blocked m x a b c
  | _ => true

/-- Include the seam, the three outstanding windows, and density on side two. -/
def close (m : Nat) (r : Word) : Bool :=
  match r, r.reverse with
  | a :: b :: c :: _, d :: e :: f :: _ =>
    allowed m d a && blocked m d a b c && blocked m e d a b && blocked m f e d a &&
    (List.range m).all (fun j => r.contains (j+1) || r.contains (((j+1)%m)+1))
  | _, _ => false

/-- Declarative domain of the classifier, by extending a word one slot
at a time. Its last parameter is the completed word in reverse order. -/
inductive Extends (m : Nat) : Nat → Word → Word → Prop
| done (r) (closed : close m r = true) : Extends m 0 r r
| add {k r s} (x : Nat) (bound : x ≤ m) (ok : step m r x = true)
    (tail : Extends m k (x :: r) s) : Extends m (k+1) r s

def search (m : Nat) (accept : Word → Bool) : Nat → Word → Bool
  | 0, r => !close m r || accept r.reverse
  | k+1, r => (List.range (m+1)).all fun x =>
      !step m r x || search m accept k (x :: r)

theorem search_complete {m k : Nat} {r s : Word} {accept : Word → Bool}
    (valid : Extends m k r s) (checked : search m accept k r = true) :
    accept s.reverse = true := by
  induction valid with
  | done r closed => simpa [search, closed] using checked
  | @add k r s x bound ok _ ih =>
    apply ih
    rw [search, List.all_eq_true] at checked
    have hx := checked x (List.mem_range.mpr (by omega))
    simpa [ok] using hx

def count (m : Nat) : Nat → Word → Nat
  | 0, r => if close m r then 1 else 0
  | k+1, r => ((List.range (m+1)).map fun x =>
      if step m r x then count m k (x :: r) else 0).sum

end Packing.Dense
end

/- 40. Packing/Orbits.lean -/
section
namespace Packing.Dense

/-- Entries are indexed from one, with zero denoting an absent link. -/
def table : List (Nat × Word) := [
  (5,[1,0,2,5,3]),
  (5,[1,3,5,2,4]),
  (7,[1,3,5,2,6]),
  (7,[1,3,6,2,4]),
  (7,[1,3,6,2,5]),
  (9,[1,4,8,2,6]),
  (7,[1,0,3,6,0,2,5]),
  (7,[1,0,3,6,2,7,5]),
  (7,[1,3,5,2,7,4,6]),
  (7,[1,3,5,7,2,4,6]),
  (9,[1,3,5,8,2,4,7]),
  (9,[1,3,6,8,2,4,7]),
  (9,[1,3,5,8,2,6,9,4,7]),
  (9,[1,3,6,8,2,5,9,4,7]),
  (9,[1,3,7,9,4,6,2,8,5]),
  (11,[1,4,7,10,2,5,8,11,3,6,9])]

def transform (m : Nat) (p : Word) (i : Nat) (a b : Bool) : Word :=
  let n := p.length
  let y := p[i]?.getD 0
  (List.range n).map fun j =>
    let k := if a then (i+j)%n else (i+n-j)%n
    let z := p[k]?.getD 0
    if z == 0 then 0 else 1 + (if b then m+z-y else m+y-z) % m

def transpose (p : Word) : Word :=
  (List.range p.length).map fun j =>
    let k := p.idxOf (j+1)
    if k == p.length then 0 else k+1

def images (m : Nat) (p : Word) : List Word :=
  (List.range p.length).flatMap fun i =>
    if p[i]?.getD 0 == 0 then [] else
    [true,false].flatMap fun a =>
      [true,false].flatMap fun b =>
        let q := transform m p i a b
        if m == p.length then [q, transpose q] else [q]

def orbitWords (n m : Nat) : List Word :=
  table.flatMap fun (l,p) =>
    if l == m && p.length == n then images m p else []

def pass (n m : Nat) : Bool :=
  search m (fun w => (orbitWords n m).contains w) (n-1) [1]

def sizes : List (Nat × Nat) :=
  [(5,5),(5,7),(5,9),(5,11),(7,7),(7,9),(7,11),(9,9),(9,11),(11,11)]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384

theorem exhaustive : (sizes.all fun p => pass p.1 p.2) = true := by decide +kernel

/-- Every completed admissible word belongs to the orbit of a printed row.
This uses kernel reduction, not native_decide or an external list of leaves. -/
theorem classification {n m : Nat} (bounds : (n,m) ∈ sizes) {r : Word}
    (stuck : Extends m (n-1) [1] r) : r.reverse ∈ orbitWords n m := by
  have h : pass n m = true := List.all_eq_true.mp exhaustive (n,m) bounds
  have h' := search_complete (accept := fun w => (orbitWords n m).contains w) stuck h
  exact List.contains_iff_mem.mp h'

#print axioms classification
end Packing.Dense
end

/- 41. Packing/Certificates.lean -/
section
/-!
All local witnesses are checked on edge lists. Vertices 0..n-1 and n..n+m-1
carry the two polygons, with slot entries shifted up by one. A missing port
edge is a constraint on the incident colors. No solver is called by Lean.
-/
namespace Packing.Local
open Packing.Dense

def edge (i j : Nat) : Edge := if i ≤ j then (i,j) else (j,i)
def ends (e : Edge) : List Nat := [e.1,e.2]
def touches (e : Edge) (v : Nat) : Bool := e.1 == v || e.2 == v
def polygon (n s : Nat) : Graph :=
  (List.range n).map fun i => edge (s+i) (s+(i+1)%n)
def base (m : Nat) (w : Word) : Graph :=
  polygon w.length 0 ++ polygon m w.length ++
    w.zipIdx.filterMap fun (x,i) =>
      if x == 0 then none else some (i,w.length+x-1)
def unused (n : Nat) (g : Graph) : List Nat :=
  (List.range n).filter fun v => (g.filter (fun e => touches e v)).length == 2

/-- Candidate chords are all pairs of unused slots of a single polygon. -/
def candidates (n : Nat) (vs : List Nat) : Graph :=
  vs.flatMap fun i => vs.filterMap fun j =>
    if i < j ∧ (i < n ↔ j < n) then some (i,j) else none

def disjoint (e f : Edge) : Bool :=
  !(touches f e.1 || touches f e.2)
def matchings : Graph → List Graph
  | [] => [[]]
  | e :: es =>
    let tail := matchings es
    tail ++ (tail.filter (fun g => g.all (disjoint e))).map (e :: ·)

/-- Two vertices are different and nonadjacent. -/
def far2 (g : Graph) (u v : Nat) : Bool := u != v && !g.contains (edge u v)

/-- No path of zero, one, or two steps between the two vertices. -/
def far3 (g : Graph) (u v : Nat) : Bool :=
  far2 g u v && g.all fun e =>
    !touches e u || (ends e).all fun z => far2 g z v

def pairOK (g : Graph) (a b : Edge × Nat) : Bool :=
  if a.2 != b.2 then true
  else if a.2 == 3 then (ends a.1).all fun u => (ends b.1).all fun v => far3 g u v
  else disjoint a.1 b.1

def checkPairs (g : Graph) : List (Edge × Nat) → Bool
  | [] => true
  | a :: rest => rest.all (pairOK g a) && checkPairs g rest

def packing (g : Graph) (c : List Nat) : Bool :=
  g.length == c.length && c.count 3 ≤ 2 && c.all (· ≤ 3) && checkPairs g (g.zip c)

/-- Colors forced on the missing stubs in increasing order of vertex. -/
def boundary (g : Graph) (c vs : List Nat) (different : Bool) : Bool :=
  vs.zipIdx.all fun (v,i) => (g.zip c).all fun (e,a) =>
    !touches e v || a != (if different then i else 0)

def buffer (g : Graph) (c vs : List Nat) : Bool :=
  (g.zip c).all fun (e,a) => a != 3 ||
    (ends e).all fun i => vs.all fun v => far2 g i v

def P : Graph := base 5 [1,3,5,2,4]
def place {α} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: place le a l
def sortNat (l : List Nat) := l.foldr (place fun x y => decide (x ≤ y)) []
def sortEdges (g : Graph) : Graph := g.foldr (place fun e f =>
  e.1 < f.1 || (e.1 == f.1 && e.2 ≤ f.2)) []

def expand (g : Graph) (n x : Nat) : Graph :=
  let nb := sortNat ((g.filter (fun e => touches e x)).map fun e => e.1+e.2-x)
  let outer := (nb.zip [x,n,n+1]).map fun (u,v) => edge u v
  sortEdges (g.filter (fun e => !touches e x) ++ outer ++ [(x,n),(x,n+1),(n,n+1)])

def T := expand P 10 0
def iso (n : Nat) (g h : Graph) (p : List Nat) : Bool :=
  sortNat p == List.range n &&
    sortEdges (g.map fun e => edge p[e.1]! p[e.2]!) == sortEdges h

/-- Spokes not present in g have a common ordinary color 0, except in the
two-terminal reduction where the prescribed colors are 0 and 1. -/
def validAction (n : Nat) (g : Graph) (act : Action) (c : List Nat) : Bool :=
  let vs := unused n g
  match act with
  | .reduce => vs.length == 2 && c.count 3 == 1 && packing g c &&
               boundary g c vs true && buffer g c vs
  | .ordinary => !(c.contains 3) && packing g c && boundary g c vs false
  | .pack => packing g c && boundary g c vs false
  | .P => n == 10 && iso n g P c
  | .T => n == 12 && iso n g T c

def supplies (m : Nat) (w : Word) (ch : Graph) (entry : Entry) : Bool :=
  let (extra,a,c) := entry
  let g := base m w ++ ch
  let n := w.length + m
  if extra == ch then validAction n g a c
  else extra.isEmpty && a == .ordinary &&
       validAction n g .ordinary (c ++ List.replicate ch.length 0)

def variants (m : Nat) (w : Word) : List Graph :=
  matchings (candidates w.length (unused (w.length+m) (base m w)))

def verified (mw : Nat × Word) (entries : List Entry) : Bool :=
  (variants mw.1 mw.2).all fun ch => entries.any (supplies mw.1 mw.2 ch)

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384

theorem everyRow : (table.all fun r => witnesses.any (verified r)) = true := by
  decide +kernel

theorem localCoverage {m : Nat} {w : Word} (inTable : (m,w) ∈ table)
    {ch : Graph} (available : ch ∈ variants m w) :
    ∃ entry, supplies m w ch entry = true := by
  obtain ⟨entries,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp everyRow _ inTable)
  obtain ⟨entry,_,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ available)
  exact ⟨entry,he⟩

theorem expandedTietze : ((List.range 12).all fun i =>
    expansions.any fun c => packing (expand T 12 i) c && c.count 3 == 2) = true := by
  decide +kernel

#print axioms localCoverage
#print axioms expandedTietze
end Packing.Local
end

/- 42. Network/Chart.lean -/
section
/-!
Edge-list semantics. A chart names the vertices of a region by
0,...,n-1. It need only record a supergraph for checking a coloring.
The relation for a named exception will require inclusion as well.
-/
namespace Packing.Local

variable {a b i j k n : Nat} {e d : Edge} {g : Graph} {c : List Nat}

theorem edge_comm (i j : Nat) : edge i j = edge j i := by
  simp only [edge]
  split <;> split <;> first | rfl | (congr 1 <;> omega)

theorem edge_cases (i j : Nat) : edge i j = (i,j) ∨ edge i j = (j,i) := by
  unfold edge
  split <;> simp

@[simp] theorem mem_ends : i ∈ ends e ↔ i = e.1 ∨ i = e.2 := by simp [ends]

theorem touched : touches e i = true ↔ i ∈ ends e := by
  simp only [touches,Bool.or_eq_true,beq_iff_eq,mem_ends]
  grind

theorem mem_edge (i j : Nat) : i ∈ ends (edge i j) ∧ j ∈ ends (edge i j) := by
  rcases edge_cases i j with he | he <;> simp [he]

theorem split_edge {L : List (Edge × Nat)} (ok : checkPairs g L = true)
    {p q : Edge × Nat} (h : p ∈ L) (k : q ∈ L) (ne : p ≠ q) :
    pairOK g p q = true ∨ pairOK g q p = true := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    change (L.all (pairOK g x) && checkPairs g L) = true at ok
    rw [Bool.and_eq_true,List.all_eq_true] at ok
    rcases List.mem_cons.mp h with rfl | hp
    · exact .inl (ok.1 _ ((List.mem_cons.mp k).resolve_left ne.symm))
    rcases List.mem_cons.mp k with rfl | kq
    · exact .inr (ok.1 _ hp)
    · exact ih ok.2 hp kq

theorem disjoint_ends (h : disjoint e d = true) (hi : i ∈ ends e) (hj : j ∈ ends d) :
    i ≠ j := by
  intro eq
  subst j
  have := touched.mpr hj
  rw [mem_ends] at hi
  simp only [disjoint,Bool.not_eq_true',Bool.or_eq_false_iff] at h
  grind

theorem packing_data (h : packing g c = true) : g.length = c.length ∧ c.count 3 ≤ 2 ∧
    (∀ a ∈ c, a ≤ 3) ∧ checkPairs g (g.zip c) = true := by
  simpa [packing,List.all_eq_true,and_assoc] using h

theorem zip_entry (le : g.length = c.length) (h : e ∈ g) : ∃ t, (e,t) ∈ g.zip c := by
  have m : e ∈ (g.zip c).map Prod.fst := by rw [List.map_fst_zip (Nat.le_of_eq le)]; exact h
  obtain ⟨⟨x,t⟩,mem,rfl⟩ := List.mem_map.mp m
  exact ⟨t,mem⟩

theorem marked_count (le : g.length = c.length) :
    ((g.zip c).filter fun p => p.2 == 3).length = c.count 3 := by
  have he := List.map_snd_zip (l₁ := g) (l₂ := c) (Nat.le_of_eq le.symm)
  conv => rhs; rw [←he]
  simp [List.count_eq_length_filter,List.filter_map,Function.comp_def]

end Packing.Local

namespace Network.Net
open Packing.Local

variable {V E : Type} (G : Net V E) (R : V → Prop)

structure Site : Prop where
  good : ∀ ⦃x⦄, R x → ¬G.Leaf x ∧ ¬G.Marked x
  single : ∀ ⦃x e d⦄, R x → G.I x e → G.I x d →
    ¬G.Interior R e → ¬G.Interior R d → e = d
  privateEnds : ∀ ⦃x y z⦄, R x → R y → ¬R z → G.Adj x z → G.Adj y z → x = y

structure Chart (n : Nat) (g : Graph) where
  site : G.Site R
  v : Nat → V
  inj : ∀ ⦃i j⦄, i < n → j < n → v i = v j → i = j
  inside : ∀ ⦃i⦄, i < n → R (v i)
  cover : ∀ ⦃x⦄, R x → ∃ i, i < n ∧ v i = x
  reflect : ∀ ⦃i j⦄, i < n → j < n → G.Adj (v i) (v j) → edge i j ∈ g

variable {G R} {n : Nat} {g : Graph} {c : List Nat}
  {i j k : Nat} {x y : V} {e d : E} {p q : Edge × Nat}

namespace Chart
variable (D : G.Chart R n g)

theorem not_adj (hi : i < n) (hj : j < n) (h : far2 g i j = true) :
    D.v i ≠ D.v j ∧ ¬G.Adj (D.v i) (D.v j) := by
  simp [far2] at h
  exact ⟨fun he => h.1 (D.inj hi hj he),fun a => h.2 (D.reflect hi hj a)⟩

theorem not_close (hi : i < n) (hj : j < n) (h : far3 g i j = true) :
    ¬ G.Close (D.v i) (D.v j) := by
  rw [far3,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨ne,no⟩ := D.not_adj hi hj h.1
  rintro (eq|a|⟨z,az,bz⟩)
  · exact ne eq
  · exact no a
  by_cases t : R z
  · obtain ⟨k,hk,rfl⟩ := D.cover t
    have hz := h.2 _ (D.reflect hi hk az)
    have he := touched.mpr (mem_edge i k).1
    simp only [he,Bool.not_true,Bool.false_or,List.all_eq_true] at hz
    exact (D.not_adj hk hj (hz _ (mem_edge i k).2)).2 bz
  · exact ne (D.site.privateEnds (D.inside hi) (D.inside hj) t az bz.rev)

/-- A row of a zipped certificate attached to an actual edge. -/
structure Row (c : List Nat) (e : E) (p : Edge × Nat) : Prop where
  mem : p ∈ g.zip c
  left : p.1.1 < n
  right : p.1.2 < n
  join : G.Join (D.v p.1.1) e (D.v p.1.2)

theorem lookup (le : g.length = c.length) (r : G.Interior R e) (i : G.I x e) :
    ∃ p, D.Row c e p := by
  obtain ⟨y,j⟩ := G.other i
  obtain ⟨u,hu,rfl⟩ := D.cover (r _ i)
  obtain ⟨v,hv,rfl⟩ := D.cover (r _ j.right)
  obtain ⟨a,mem⟩ := zip_entry le (D.reflect hu hv ⟨_,j⟩)
  rcases edge_cases u v with he | he
  · rw [he] at mem; exact ⟨_,mem,hu,hv,j⟩
  · rw [he] at mem; exact ⟨_,mem,hv,hu,j.rev⟩

variable {D}

theorem Row.bound (h : D.Row c e p) (ok : packing g c = true) : p.2 ≤ 3 :=
  (packing_data ok).2.2.1 _ (List.of_mem_zip h.mem).2

theorem Row.index (h : D.Row c e p) (i : G.I x e) : ∃ j ∈ Packing.Local.ends p.1, j < n ∧ D.v j = x := by
  rcases h.join.all i with he | he
  · exact ⟨_,mem_ends.mpr (.inl rfl),h.left,he.symm⟩
  · exact ⟨_,mem_ends.mpr (.inr rfl),h.right,he.symm⟩

theorem Row.touches_at (h : D.Row c e p) (hi : i < n) (ix : G.I (D.v i) e) :
    touches p.1 i = true := by
  obtain ⟨j,m,hj,eq⟩ := h.index ix
  rw [D.inj hj hi eq] at m
  exact touched.mpr m

theorem Row.diff (h : D.Row c e p) (k : D.Row c d q) (ne : e ≠ d) : p ≠ q := by
  rintro rfl
  exact ne (h.join.same k.join)

theorem Row.plain (h : D.Row c e p) (k : D.Row c d q) (eq : p.2 = q.2)
    (a : p.2 ≠ 3) (ok : pairOK g p q = true) (i : G.I x e) (j : G.I x d) : False := by
  have dis : disjoint p.1 q.1 = true := by simpa [pairOK,←eq,a] using ok
  obtain ⟨u,hu,bu,eu⟩ := h.index i
  obtain ⟨v,hv,bv,ev⟩ := k.index j
  exact disjoint_ends dis hu hv (D.inj bu bv (eu.trans ev.symm))

theorem Row.unique (h : D.Row c e p) (k : D.Row c d q) (eq : p.2 = q.2)
    (a : p.2 ≠ 3) (ok : packing g c = true) (i : G.I x e) (j : G.I x d) : e = d := by
  apply Classical.byContradiction
  intro ne
  rcases split_edge (packing_data ok).2.2.2 h.mem k.mem (h.diff k ne) with m | m
  · exact h.plain k eq a m i j
  · exact k.plain h eq.symm (eq ▸ a) m j i

theorem Row.special (h : D.Row c e p) (k : D.Row c d q) (a : p.2 = 3)
    (b : q.2 = 3) (ok : pairOK g p q = true) : G.Far e d := by
  simp [pairOK,a,b,List.all_eq_true] at ok
  intro x i y j
  obtain ⟨u,hu,bu,rfl⟩ := h.index i
  obtain ⟨v,hv,bv,rfl⟩ := k.index j
  apply D.not_close bu bv
  rcases mem_ends.mp hu with rfl|rfl <;> rcases mem_ends.mp hv with rfl|rfl <;> grind

theorem Row.far (h : D.Row c e p) (k : D.Row c d q) (a : p.2 = 3)
    (b : q.2 = 3) (ok : packing g c = true) (ne : e ≠ d) : G.Far e d := by
  rcases split_edge (packing_data ok).2.2.2 h.mem k.mem (h.diff k ne) with m | m
  · exact h.special k a b m
  · exact (k.special h b a m).rev

end Chart
end Network.Net
end

/- 43. Network/Paint.lean -/
section
/-! Turning a list of digits into a patch of the same cost. -/
namespace Network.Net
open Packing.Local

structure Palette where
  a : Hue
  b : Hue
  c : Hue
  tri : Hue.Tri a b c

namespace Palette

def basic : Palette := ⟨.X,.Y,.Z,by unfold Hue.Tri; decide⟩

def use (P : Palette) (t : Nat) : Option Hue :=
  if t = 0 then some P.a else if t = 1 then some P.b else
    if t = 2 then some P.c else none

variable {P : Palette} {i j : Nat} {a : Hue}

theorem inj (h : P.use i = some a) (k : P.use j = some a) : i = j := by
  obtain ⟨ab,ac,bc⟩ := P.tri
  unfold use at h k
  split at h <;> split at k <;> grind

theorem blank (hi : i ≤ 3) (h : P.use i = none) : i = 3 := by
  unfold use at h
  split at h <;> grind

theorem ordinary (h : P.use i = some a) : i ≠ 3 := by
  rintro rfl
  contradiction
end Palette

variable {V E : Type} {G : Net V E} {R : V → Prop} {n : Nat} {g : Graph}
  {f h : Paint E} {c : List Nat} {e d : E} {x : V} {P : Palette}

namespace Chart
variable (D : G.Chart R n g)

/-- Exterior colors agree with one of the port slots checked by the
Boolean certificate. The second coordinate numbers the slots from 0. -/
def Fits (f : Paint E) (P : Palette) (ports : List Nat) (diff : Bool) :=
  ∀ ⦃i e⦄, i < n → G.I (D.v i) e → ¬G.Interior R e →
    ∃ j, (i,j) ∈ ports.zipIdx ∧ f e = P.use (if diff then j else 0)

def Painted (f h : Paint E) (c : List Nat) (P : Palette) :=
  (∀ ⦃e⦄, ¬G.Interior R e → h e = f e) ∧
  (∀ ⦃e⦄, G.Interior R e → (∃ x, G.I x e) ∨ h e = none →
    ∃ p, D.Row c e p ∧ h e = P.use p.2)

theorem paint (f : Paint E) (P : Palette) (ok : packing g c = true) :
    ∃ h, D.Painted f h c P := by
  classical
  let u := fun e => if found : ∃ p, D.Row c e p then P.use (Classical.choose found).2
    else some Hue.X
  let h := fun e => if G.Interior R e then u e else f e
  refine ⟨h,fun _ no => if_neg no,?_⟩
  intro e t bound
  by_cases yes : ∃ p, D.Row c e p
  · exact ⟨Classical.choose yes,Classical.choose_spec yes,by simp only [h,if_pos t,u,dif_pos yes]⟩
  rcases bound with ⟨x,i⟩ | he
  · exact False.elim (yes (D.lookup (packing_data ok).1 t i))
  · simp only [h,if_pos t,u,dif_neg yes] at he
    contradiction

variable {D} {ports : List Nat} {diff : Bool} {a : Hue}

theorem Painted.at_port (ph : D.Painted f h c P)
    (fits : D.Fits f P ports diff) (bd : boundary g c ports diff = true)
    (t : R x) (i : G.I x e) (j : G.I x d)
    (ie : G.Interior R e) (od : ¬G.Interior R d)
    (he : h e = some a) (hd : h d = some a) : False := by
  obtain ⟨k,hk,rfl⟩ := D.cover t
  obtain ⟨l,ml,col⟩ := fits hk j od
  obtain ⟨p,row,eq⟩ := ph.2 ie (.inl ⟨_,i⟩)
  rw [eq] at he
  rw [ph.1 od,col] at hd
  have same := Palette.inj he hd
  have test := List.all_eq_true.mp (List.all_eq_true.mp bd _ ml) _ row.mem
  have touch := row.touches_at hk i
  simp [touch,same] at test

theorem Painted.proper (ph : D.Painted f h c P) (ok : packing g c = true)
    (fits : D.Fits f P ports diff) (bd : boundary g c ports diff = true)
    (t : R x) : G.ProperAt h x := by
  intro e d a i j he hd
  by_cases ie : G.Interior R e
  · by_cases id : G.Interior R d
    · obtain ⟨p,rp,ep⟩ := ph.2 ie (.inl ⟨_,i⟩)
      obtain ⟨q,rq,eq⟩ := ph.2 id (.inl ⟨_,j⟩)
      rw [ep] at he
      rw [eq] at hd
      exact rp.unique rq (Palette.inj he hd) (Palette.ordinary he) ok i j
    · exact False.elim (ph.at_port fits bd t i j ie id he hd)
  · by_cases id : G.Interior R d
    · exact False.elim (ph.at_port fits bd t j i id ie hd he)
    · exact D.site.single t i j ie id

theorem Painted.hole (ph : D.Painted f h c P) (ok : packing g c = true)
    (t : G.Interior R e) (he : h e = none) :
    ∃ p, D.Row c e p ∧ p.2 = 3 := by
  obtain ⟨p,r,hp⟩ := ph.2 t (.inr he)
  exact ⟨_,r,Palette.blank (r.bound ok) (hp.symm.trans he)⟩

theorem Painted.cost (ph : D.Painted f h c P) (ok : packing g c = true) :
    ∃ l : List E, l.length ≤ c.count 3 ∧
      ∀ ⦃e⦄, G.Interior R e → h e = none → e ∈ l := by
  classical
  let edgeLabel := fun p => if yes : ∃ e, D.Row c e p then some (Classical.choose yes)
    else none
  let rows := (g.zip c).filter fun p => p.2 == 3
  refine ⟨rows.filterMap edgeLabel,?_,?_⟩
  · exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq (marked_count (packing_data ok).1))
  intro e t m
  obtain ⟨p,r,hp⟩ := ph.hole ok t m
  have yes : ∃ e, D.Row c e p := ⟨_,r⟩
  have same := (Classical.choose_spec yes).join.same r.join
  exact List.mem_filterMap.mpr ⟨_,List.mem_filter.mpr ⟨r.mem,beq_iff_eq.mpr hp⟩,
    by simp [edgeLabel,yes,same]⟩

theorem Painted.patch (ph : D.Painted f h c P) (ok : packing g c = true)
    (fits : D.Fits f P ports diff) (bd : boundary g c ports diff = true) :
    G.Patch R f h (c.count 3) := by
  refine ⟨ph.1,fun _ t => ph.proper ok fits bd t,ph.cost ok,
    fun _ t _ _ i => D.site.good (t _ i),?_⟩
  intro e d te he td hd ne
  obtain ⟨p,r,hp⟩ := ph.hole ok te he
  obtain ⟨q,s,hq⟩ := ph.hole ok td hd
  exact r.far s hp hq ok ne

/-- The buffer is internal to the named graph. Crossing the boundary
will cost at least one additional step. -/
theorem Painted.buffered (ph : D.Painted f h c P) (ok : packing g c = true)
    (fits : D.Fits f P ports diff) (buf : buffer g c ports = true)
    (te : G.Interior R e) (he : h e = none) (ix : G.I x e)
    {y : V} (ry : R y) (iy : G.I y d) (td : ¬G.Interior R d) :
    x ≠ y ∧ ¬G.Adj x y := by
  obtain ⟨k,hk,rfl⟩ := D.cover ry
  obtain ⟨l,ml,_⟩ := fits hk iy td
  have m : k ∈ ports := by
    rw [← List.zipIdx_map_fst 0 ports]
    exact List.mem_map.mpr ⟨_,ml,rfl⟩
  obtain ⟨p,r,hp⟩ := ph.hole ok te he
  obtain ⟨u,hu,bu,rfl⟩ := r.index ix
  have test := List.all_eq_true.mp buf _ r.mem
  simp [hp,List.all_eq_true] at test
  apply D.not_adj bu hk
  rcases mem_ends.mp hu with rfl | rfl
  · exact test.1 _ m
  · exact test.2 _ m

#print axioms Painted.patch
end Chart
end Network.Net
end

/- 44. Network/Tripod.lean -/
section
/-! Describe a replacement by three explicit legs. -/
namespace Network.Net

variable {V E : Type} (G : Net V E) (R : V → Prop)

structure Leg (e : E) (t : V) : Prop where
  start : ∃ y, R y ∧ G.I y e
  endpoint : ∀ x, ¬R x → G.I x e → x = t
  present : ¬R t → G.I t e

variable {G R} {x y z b : V} {e d s : E}

theorem Join.leg (j : G.Join x e y) (r : R x) : G.Leg R e y :=
  ⟨⟨x,r,j.left⟩,fun _ h i => (j.all i).resolve_left (fun he => h (he.symm ▸ r)),
    fun _ => j.right⟩

theorem Interior.leg (h : G.Interior R e) (i : G.I x e) (t : R y) : G.Leg R e y :=
  ⟨⟨x,h _ i,i⟩,fun _ r j => False.elim (r (h _ j)),fun r => False.elim (r t)⟩

structure Tripod (G : Net V E) (R : V → Prop) (b : V) (e d s : E)
    (x y z : V) : Prop where
  center : R b
  live : ∀ x, R x → G.Live x
  full : ∀ x, R x → ¬G.Leaf x
  distinct : e ≠ d ∧ e ≠ s ∧ d ≠ s
  tips : x ≠ y ∧ x ≠ z ∧ y ≠ z
  ne : x ≠ b ∧ y ≠ b ∧ z ≠ b
  first : G.Leg R e x
  second : G.Leg R d y
  third : G.Leg R s z
  covers : ∀ ⦃u t v⦄, ¬R u → G.I u t → R v → G.I v t → t = e ∨ t = d ∨ t = s

namespace Tripod
variable (T : G.Tripod R b e d s x y z)

noncomputable def tip (e d : E) (x y z : V) (t : E) : V := by
  classical
  exact if t = e then x else if t = d then y else z

include T
theorem part {t : E} (a : t = e ∨ t = d ∨ t = s) :
    (t = e ∧ tip e d x y z t = x) ∨ (t = d ∧ tip e d x y z t = y) ∨
    (t = s ∧ tip e d x y z t = z) := by
  obtain ⟨ed,es,ds⟩ := T.distinct
  rcases a with rfl | rfl | rfl <;> simp [tip,Ne.symm ed,Ne.symm es,Ne.symm ds]

theorem leg {t : E} (a : t = e ∨ t = d ∨ t = s) :
    G.Leg R t (tip e d x y z t) := by
  rcases T.part a with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;> rw [k,h]
  · exact T.first
  · exact T.second
  · exact T.third

noncomputable def fan : G.Fan R where
  b := b
  center := T.center
  live := T.live
  full := T.full
  arm t := t = e ∨ t = d ∨ t = s
  three := ⟨e,d,s,T.distinct.1,T.distinct.2.1,T.distinct.2.2,fun _ => .rfl⟩
  tip := tip e d x y z
  other := by
    intro t a
    obtain ⟨xb,yb,zb⟩ := T.ne
    have := T.part a
    grind
  inj := by
    intro u v h k eq
    obtain ⟨xy,xz,yz⟩ := T.tips
    have := T.part h
    have := T.part k
    grind
  origin := fun _ h => (T.leg h).start
  exit := by
    intro u t v h i r j
    have a := T.covers h i r j
    exact ⟨a,(T.leg a).endpoint u h i⟩
  enters := fun _ h => (T.leg h).present

theorem smaller (N : Catalog V) {v : V} (h : R v) (vb : v ≠ b)
    (vx : v ≠ x) (vy : v ≠ y) (vz : v ≠ z) :
    T.fan.graph.order N < G.order N := by
  apply T.fan.smaller N h vb
  intro t a
  change v ≠ tip e d x y z t
  have := T.part a
  grind

theorem star : T.fan.graph.Star b e d s :=
  ⟨T.fan.at_b.mpr (.inl rfl),T.fan.at_b.mpr (.inr (.inl rfl)),
   T.fan.at_b.mpr (.inr (.inr rfl)),T.distinct.1,T.distinct.2.1,T.distinct.2.2,
   fun _ => T.fan.at_b.mp⟩

theorem lastLeg : T.fan.graph.Join b s z := by
  have h : T.fan.arm s := .inr (.inr rfl)
  have j := T.fan.hub h
  have eq : T.fan.tip s = z := by
    change tip e d x y z s = z
    simp [tip,T.distinct.2.1.symm,T.distinct.2.2.symm]
  rw [eq] at j
  exact j

end Tripod
end Network.Net
end

/- 45. Network/Embedding.lean -/
section
/-! Finite cubic graphs described by a list. An injection preserving
the listed edges is automatically an isomorphism onto the whole live
graph if it is connected and the list gives three neighbors everywhere. -/
namespace Packing.Local

/-- Scan the edge list once instead of testing every possible neighbor.
Only increasing pairs can equal edge i j. -/
def neighborAt (i : Nat) (e : Edge) : Option Nat :=
  if e.1 == i && decide (i ≤ e.2) then some e.2
  else if e.2 == i && decide (e.1 < i) then some e.1 else none

theorem scan_edge {i j : Nat} {e : Edge} : neighborAt i e = some j ↔ edge i j = e := by
  rcases e with ⟨x,y⟩
  simp only [neighborAt,edge,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  grind

private def distinct : List Nat → List Nat
  | [] => []
  | i :: is => if is.contains i then distinct is else i :: distinct is

private theorem distinct_mem {i : Nat} {l : List Nat} : i ∈ distinct l ↔ i ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons j t ih =>
    rw [distinct]
    split
    · rename_i h
      have m : j ∈ t := List.contains_iff_mem.mp h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (fun h => h.symm ▸ m) id⟩
    · simp only [List.mem_cons,ih]

private theorem distinct_nd (l : List Nat) : (distinct l).Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons j t ih =>
    rw [distinct]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun h' => h (List.contains_iff_mem.mpr (distinct_mem.mp h')),ih⟩

def nbrs (n : Nat) (g : Graph) (i : Nat) : List Nat :=
  distinct ((g.filterMap (neighborAt i)).filter (· < n))

def fullAt (n : Nat) (g : Graph) (i : Nat) : Bool := (nbrs n g i).length == 3
def full (n : Nat) (g : Graph) : Bool := (List.range n).all (fullAt n g)

variable {i j n : Nat} {g : Graph}

@[simp] theorem neighbor : j ∈ nbrs n g i ↔ j < n ∧ edge i j ∈ g := by
  simp [nbrs,distinct_mem,List.mem_filterMap,scan_edge,and_comm]

theorem nbrs_nd : (nbrs n g i).Nodup := distinct_nd _

theorem three (h : fullAt n g i = true) :
    ∃ a b c, a ∈ nbrs n g i ∧ b ∈ nbrs n g i ∧ c ∈ nbrs n g i ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have nd : (nbrs n g i).Nodup := nbrs_nd
  have len : (nbrs n g i).length = 3 := beq_iff_eq.mp h
  generalize nbrs n g i = l at nd len ⊢
  match l with
  | [a,b,c] =>
    simp at nd
    exact ⟨a,b,c,by simp,by simp,by simp,nd.1.1,nd.1.2,nd.2⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem fullP : full 10 P = true := by decide +kernel
theorem fullT : full 12 T = true := by decide +kernel

end Packing.Local

namespace Network.Net
open Packing.Local
variable {V E : Type} (G : Net V E)

structure Model (n : Nat) (g : Graph) where
  v : Nat → V
  inj : ∀ ⦃i j⦄, i < n → j < n → v i = v j → i = j
  preserve : ∀ ⦃i j⦄, i < n → j < n → edge i j ∈ g → G.Adj (v i) (v j)

def Petersen := Nonempty (G.Model 10 P)
def Tietze := Nonempty (G.Model 12 T)
def Exceptional := G.Petersen ∨ G.Tietze

variable {G} {x y z u : V} {e d s : E} {n : Nat} {g : Graph} {i j : Nat}

theorem star_joins (a : G.Join x e y) (b : G.Join x d z) (c : G.Join x s u)
    (yz : y ≠ z) (yu : y ≠ u) (zu : z ≠ u) : G.Star x e d s := by
  have ed : e ≠ d := by rintro rfl; exact yz (b.unique a)
  have es : e ≠ s := by rintro rfl; exact yu (c.unique a)
  have ds : d ≠ s := by rintro rfl; exact zu (c.unique b)
  obtain ⟨l,t⟩ := G.star a.left b.left ed
  have hs := ((t.all _ c.left).resolve_left es.symm).resolve_left ds.symm
  exact hs.symm ▸ t

namespace Model
variable (U : G.Model n g)

theorem saturated (hi : i < n) (fi : fullAt n g i = true) :
    G.Live (U.v i) ∧ ¬G.Leaf (U.v i) ∧
      ∀ y, G.Adj (U.v i) y → ∃ j ∈ nbrs n g i, U.v j = y := by
  obtain ⟨a,b,c,ma,mb,mc,ab,ac,bc⟩ := three fi
  obtain ⟨ha,ea⟩ := neighbor.mp ma
  obtain ⟨hb,eb⟩ := neighbor.mp mb
  obtain ⟨hc,ec⟩ := neighbor.mp mc
  obtain ⟨e,ja⟩ := U.preserve hi ha ea
  obtain ⟨d,jb⟩ := U.preserve hi hb eb
  obtain ⟨s,jc⟩ := U.preserve hi hc ec
  have st := star_joins ja jb jc (fun h => ab (U.inj ha hb h))
    (fun h => ac (U.inj ha hc h)) (fun h => bc (U.inj hb hc h))
  refine ⟨⟨_,ja.left⟩,st.not_leaf,?_⟩
  rintro y ⟨t,hy⟩
  rcases st.all _ hy.left with rfl | rfl | rfl
  · exact ⟨_,ma,hy.unique ja⟩
  · exact ⟨_,mb,hy.unique jb⟩
  · exact ⟨_,mc,hy.unique jc⟩

theorem whole (fi : full n g = true) (pos : 0 < n) (conn : G.Connected) :
    ∀ x, G.Live x → ∃ i, i < n ∧ U.v i = x := by
  have sat := fun i hi => U.saturated (i := i) hi (List.all_eq_true.mp fi _ (List.mem_range.mpr hi))
  refine conn (fun x => ∃ i, i < n ∧ U.v i = x) ⟨_,(sat 0 pos).1,0,pos,rfl⟩ ?_
  rintro x y a ⟨i,hi,rfl⟩
  obtain ⟨j,hj,eq⟩ := (sat i hi).2.2 y a
  exact ⟨j,(neighbor.mp hj).1,eq⟩

include U in
theorem no_leaf (fi : full n g = true) (pos : 0 < n) (conn : G.Connected)
    (h : G.Live x) : ¬G.Leaf x := by
  obtain ⟨i,hi,rfl⟩ := U.whole fi pos conn x h
  exact (U.saturated hi (List.all_eq_true.mp fi _ (List.mem_range.mpr hi))).2.1

theorem reflect (fi : full n g = true) (hi : i < n) (hj : j < n)
    (h : G.Adj (U.v i) (U.v j)) : edge i j ∈ g := by
  obtain ⟨k,mk,eq⟩ := (U.saturated hi (List.all_eq_true.mp fi _ (List.mem_range.mpr hi))).2.2 _ h
  obtain ⟨hk,he⟩ := neighbor.mp mk
  rw [U.inj hk hj eq] at he
  exact he

end Model

theorem every_edge (G : Net V E) (e : E) : G.Interior G.Live e := fun _ i => ⟨_,i⟩

theorem no_leaves_site (no : ∀ x, G.Live x → ¬G.Leaf x) : G.Site G.Live := by
  refine ⟨?_,fun _ e _ _ _ _ h => False.elim (h (G.every_edge e)),?_⟩
  · intro x h
    refine ⟨no x h,?_⟩
    rintro ⟨y,⟨e,j⟩,leaf⟩
    exact no y ⟨_,j.right⟩ leaf
  · rintro x y z _ _ hz ⟨e,j⟩
    exact False.elim (hz ⟨e,j.right⟩)

def Model.chart (U : G.Model n g) (fi : full n g = true) (pos : 0 < n) (conn : G.Connected) :
    G.Chart G.Live n g where
  site := no_leaves_site (fun _ => U.no_leaf fi pos conn)
  v := U.v
  inj := U.inj
  inside := fun _ hi => (U.saturated hi (List.all_eq_true.mp fi _ (List.mem_range.mpr hi))).1
  cover := U.whole fi pos conn
  reflect := fun _ _ => U.reflect fi

theorem Exceptional.no_leaf (h : G.Exceptional) (conn : G.Connected)
    (live : G.Live x) : ¬ G.Leaf x := by
  rcases h with hp|ht
  · obtain ⟨U⟩ := hp
    exact U.no_leaf fullP (by decide) conn live
  · obtain ⟨U⟩ := ht
    exact U.no_leaf fullT (by decide) conn live

end Network.Net
end

/- 46. Network/Ports.lean -/
section
/-!
Interpreting the unfilled positions. A listed pair of ports really
gives two edges of the host graph. This uses the induced graph on
the region and that the host vertices there are cubic.
-/
namespace Network.Net
open Packing.Local
variable {V E : Type} {G : Net V E} {R : V → Prop} {n : Nat} {g : Graph}
  {i j k : Nat} {f : Paint E} {x y z : V} {e d : E}

def Common (G : Net V E) (R : V → Prop) (f : Paint E) :=
  ∀ ⦃x e⦄, R x → G.I x e → ¬G.Interior R e → f e = some Hue.X

theorem exit_iff (i : G.I x e) (r : R x) :
    ¬G.Interior R e ↔ ∃ y, G.Join x e y ∧ ¬R y := by
  obtain ⟨y,j⟩ := G.other i
  refine ⟨fun h => ⟨y,j,fun t => h ?_⟩,?_⟩
  · intro z k
    rcases j.all k with rfl|rfl <;> assumption
  · rintro ⟨z,k,t⟩
    exact outer k.right t

namespace Chart
variable (D : G.Chart R n g)

def ExactEdges := ∀ ⦃i j⦄, i < n → j < n → edge i j ∈ g → G.Adj (D.v i) (D.v j)

def model (h : D.ExactEdges) : G.Model n g := ⟨D.v,D.inj,h⟩

def ListsPorts (ports : List Nat) :=
  ∀ ⦃i e⦄, i < n → G.I (D.v i) e → ¬G.Interior R e → i ∈ ports

theorem lists {ports : List Nat} (h : D.ExactEdges)
    (ok : ((List.range n).all fun i => ports.contains i || fullAt n g i) = true) :
    D.ListsPorts ports := by
  intro i e hi ix t
  have r := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  rw [Bool.or_eq_true,List.contains_iff_mem] at r
  refine r.resolve_right ?_
  intro fi
  obtain ⟨y,j,hy⟩ := (exit_iff ix (D.inside hi)).mp t
  obtain ⟨k,mk,hk⟩ := ((D.model h).saturated hi fi).2.2 y ⟨_,j⟩
  exact hy (hk ▸ D.inside (neighbor.mp mk).1)

theorem gate (hi : i < n) (two : (nbrs n g i).length = 2) :
    ∃ e, G.I (D.v i) e ∧ ¬G.Interior R e := by
  have bad (a b c : E) (st : G.Star (D.v i) a b c)
      (ra : G.Interior R a) (rb : G.Interior R b) (rc : G.Interior R c) : False := by
    have next : ∀ e, G.I (D.v i) e → G.Interior R e →
        ∃ j ∈ nbrs n g i, G.Join (D.v i) e (D.v j) := by
      intro e ie r
      obtain ⟨y,j⟩ := G.other ie
      obtain ⟨k,hk,rfl⟩ := D.cover (r _ j.right)
      exact ⟨k,neighbor.mpr ⟨hk,D.reflect hi hk ⟨_,j⟩⟩,j⟩
    obtain ⟨u,mu,ja⟩ := next a st.l ra
    obtain ⟨v,mv,jb⟩ := next b st.m rb
    obtain ⟨w,mw,jc⟩ := next c st.r rc
    have uv : u ≠ v := by rintro rfl; exact st.lm (ja.same jb)
    have uw : u ≠ w := by rintro rfl; exact st.lr (ja.same jc)
    have vw : v ≠ w := by rintro rfl; exact st.mr (jb.same jc)
    have nd : [u,v,w].Nodup := by simp [uv,uw,vw]
    have sub : [u,v,w] ⊆ nbrs n g i := by
      intro t ht
      simp at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    have bound := (Lists.size nd sub).1
    rw [two] at bound
    contradiction
  apply Classical.byContradiction
  intro no
  have all : ∀ e, G.I (D.v i) e → G.Interior R e :=
    fun e ix => Classical.byContradiction (fun t => no ⟨e,ix,t⟩)
  apply (D.site.good (D.inside hi)).1
  intro e d u v
  apply Classical.byContradiction
  intro ne
  obtain ⟨s,st⟩ := G.star u v ne
  exact bad e d s st (all e u) (all d v) (all s st.r)

variable {D}

theorem ListsPorts.fits {ports : List Nat} (h : D.ListsPorts ports) (same : G.Common R f) :
    D.Fits f Palette.basic ports false := by
  intro i e hi ix t
  have m : i ∈ ports.zipIdx.map Prod.fst := by rw [List.zipIdx_map_fst]; exact h hi ix t
  obtain ⟨⟨_,j⟩,mem,rfl⟩ := List.mem_map.mp m
  exact ⟨j,mem,same (D.inside hi) ix t⟩

structure Gates (D : G.Chart R n g) (i j : Nat) (e d : E) : Prop where
  left : i < n
  right : j < n
  ne : i ≠ j
  first : G.I (D.v i) e
  second : G.I (D.v j) d
  outL : ¬G.Interior R e
  outR : ¬G.Interior R d
  ports : D.ListsPorts [i,j]

namespace Gates
variable (B : D.Gates i j e d)
include B

theorem distinct : D.v i ≠ D.v j := fun eq => B.ne (D.inj B.left B.right eq)

theorem edges : e ≠ d := by
  rintro rfl
  apply B.outL
  have join : G.Join (D.v i) e (D.v j) := ⟨B.first,B.second,B.distinct⟩
  intro x h
  rcases join.all h with rfl|rfl
  · exact D.inside B.left
  · exact D.inside B.right

theorem locate {s : E} (hk : k < n) (ix : G.I (D.v k) s) (t : ¬G.Interior R s) :
    (k = i ∧ s = e) ∨ (k = j ∧ s = d) := by
  have m := B.ports hk ix t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact .inl ⟨rfl,D.site.single (D.inside hk) ix B.first t B.outL⟩
  · exact .inr ⟨rfl,D.site.single (D.inside hk) ix B.second t B.outR⟩

theorem only {s : E} (r : R x) (ix : G.I x s) (t : ¬G.Interior R s) :
    s = e ∨ s = d := by
  obtain ⟨k,hk,rfl⟩ := D.cover r
  exact (B.locate hk ix t).imp And.right And.right

theorem fits {P : Palette} (a : f e = some P.a) (b : f d = some P.b) :
    D.Fits f P [i,j] true := by
  intro k s hk ix t
  rcases B.locate hk ix t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨0,by simp,a⟩
  · exact ⟨1,by simp,b⟩

theorem tripod {l : E} (il : G.Interior R l) (has : ∃ x, G.I x l) :
    ∃ u v, ¬R u ∧ ¬R v ∧ G.Tripod R (D.v i) e d l u v (D.v j) := by
  obtain ⟨u,ju,ou⟩ := (exit_iff B.first (D.inside B.left)).mp B.outL
  obtain ⟨v,jv,ov⟩ := (exit_iff B.second (D.inside B.right)).mp B.outR
  obtain ⟨x,ix⟩ := has
  have uv : u ≠ v := by
    rintro rfl
    exact B.distinct (D.site.privateEnds (D.inside B.left) (D.inside B.right) ou ⟨_,ju⟩ ⟨_,jv⟩)
  have ri := D.inside B.left
  have rj := D.inside B.right
  refine ⟨u,v,ou,ov,⟨ri,?_,fun _ t => (D.site.good t).1,
    ⟨B.edges,fun eq => B.outL (eq.symm ▸ il),fun eq => B.outR (eq.symm ▸ il)⟩,
    ⟨uv,fun eq => ou (eq.symm ▸ rj),fun eq => ov (eq.symm ▸ rj)⟩,
    ⟨ju.ne.symm,fun eq => ov (eq.symm ▸ ri),B.distinct.symm⟩,
    ju.leg ri,jv.leg rj,il.leg ix rj,?_⟩⟩
  · intro y ry
    apply Classical.byContradiction
    intro no
    exact (D.site.good ry).1 (fun a _ ia => False.elim (no ⟨a,ia⟩))
  · intro y a z hy iy rz iz
    exact (B.only rz iz (outer iy hy)).imp_right Or.inl

end Gates
end Chart
end Network.Net
end

/- 47. Packing/Sequence.lean -/
section
/-!
A semantic interface to the prefix recursion. Positions start at 0 and
the positive symbols are one-based labels on the second polygon.
-/
namespace Packing.Dense

structure Sequence (n m : Nat) (p : Nat → Nat) : Prop where
  size : 5 ≤ n
  start : p 0 = 1
  period : ∀ i, p (n+i) = p i
  bound : ∀ i, p i ≤ m
  unique : ∀ i j, i < n → j < n → p i ≠ 0 → p i = p j → i = j
  joins : ∀ i, allowed m (p (i+1)) (p i) = true
  window : ∀ i, blocked m (p (i+3)) (p (i+2)) (p (i+1)) (p i) = true
  dense : ∀ j, j < m → ∃ i, i < n ∧ (p i = j+1 ∨ p i = ((j+1)%m)+1)

def back (p : Nat → Nat) (l : Nat) := ((List.range l).map p).reverse
theorem back_succ (p : Nat → Nat) (l : Nat) : back p (l+1) = p l :: back p l := by
  simp [back,List.range_succ]
theorem back_three (p : Nat → Nat) (l : Nat) (hl : 3 ≤ l) :
    back p l = p (l-1) :: p (l-2) :: p (l-3) :: back p (l-3) := by
  rw [show l = (l-3)+3 by omega]
  simp only [back_succ,Nat.add_sub_cancel]
  congr 2 <;> omega

@[simp] theorem mem_back {l a : Nat} {p : Nat → Nat} :
    a ∈ back p l ↔ ∃ i, i < l ∧ p i = a := by
  simp [back]

namespace Sequence
variable {n m i : Nat} {p : Nat → Nat} (P : Sequence n m p)
include P

theorem next (hi : 0 < i) (hi' : i < n) : step m (back p i) (p i) = true := by
  have fresh : (p i == 0 || !(back p i).contains (p i)) = true := by
    by_cases z : p i = 0
    · simp [z]
    have no : p i ∉ back p i := by
      rw [mem_back]
      rintro ⟨j,hj,eq⟩
      exact (Nat.ne_of_gt hj) (P.unique i j hi' (by omega) z eq.symm)
    simp [no]
  unfold step
  simp only [fresh,Bool.true_and]
  rw [Bool.and_eq_true]
  constructor
  · obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
    rw [back_succ]
    exact P.joins _
  · by_cases small : i < 3
    · have h : i = 1 ∨ i = 2 := by omega
      rcases h with rfl|rfl <;> rfl
    obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3,by omega⟩
    rw [back_succ,back_succ,back_succ]
    exact P.window _

theorem last : close m (back p n) = true := by
  have hn := P.size
  have len : 3 ≤ n := by omega
  have first : ∃ t, (back p n).reverse = p 0 :: p 1 :: p 2 :: t := by
    unfold back
    rw [List.reverse_reverse]
    obtain ⟨k,eq⟩ : ∃ k, n = 3+k := ⟨n-3,by omega⟩
    rw [eq,List.range_add,List.map_append]
    exact ⟨_,rfl⟩
  have final : ((List.range m).all (fun j =>
      (back p n).contains (j+1) || (back p n).contains (((j+1)%m)+1))) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    obtain ⟨i,hi,h⟩ := P.dense j (List.mem_range.mp hj)
    rw [Bool.or_eq_true,List.contains_iff_mem,List.contains_iff_mem,mem_back,mem_back]
    exact h.imp (fun eq => ⟨i,hi,eq⟩) (fun eq => ⟨i,hi,eq⟩)
  obtain ⟨t,rev⟩ := first
  have done := back_three p n len
  have z : p n = p 0 := P.period 0
  have a := P.joins (n-1)
  have b := P.window (n-3)
  have c := P.window (n-2)
  have d := P.window (n-1)
  rw [show n-1+1=n by omega,z] at a
  rw [show n-3+3=n by omega,z,show n-3+2=n-1 by omega,show n-3+1=n-2 by omega] at b
  rw [show n-2+3=n+1 by omega,P.period,show n-2+2=n by omega,z,
    show n-2+1=n-1 by omega] at c
  rw [show n-1+3=n+2 by omega,P.period,show n-1+2=n+1 by omega,P.period,
    show n-1+1=n by omega,z] at d
  unfold close
  rw [rev,done]
  rw [done] at final
  simp only [a,b,c,d,final,Bool.true_and]

theorem extend (k : Nat) (hi : 0 < i) (eq : i+k = n) :
    Extends m k (back p i) (back p n) := by
  induction k generalizing i with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    exact .done _ P.last
  | succ k ih =>
    exact .add (p i) (P.bound i) (P.next hi (by omega))
      (by rw [← back_succ]; exact ih (by omega) (by omega))

theorem accepted : Extends m (n-1) [1] ((List.range n).map p).reverse := by
  have h := P.extend (i := 1) (n-1) (by decide) (by have := P.size; omega)
  rw [show back p 1 = [p 0] by rfl,P.start] at h
  exact h

#print axioms accepted
end Sequence
end Packing.Dense
end

/- 48. Packing/Gaps.lean -/
section
/-! Finite search for the one forbidden position. The second polygon
has length five. Start the first at the restricted position, placing
the link of position two at position zero on the second polygon. -/
namespace Packing.Gaps
open Dense

def finish : Word → Bool
  | a :: b :: c :: l => a == 0 && 2 ≤ l.length && l.length % 2 == 0 && blocked 5 0 a b c
  | _ => false

/-- An exhausted search budget rejects every prefix. Acceptance proves
the cutoff sufficient even without a separate bound on the length. -/
def test (accept : Word → Bool) : Nat → Word → Bool
  | 0, _ => false
  | k+1, r => (!finish r || accept r.reverse) &&
    (List.range 6).all fun x => !step 5 r x || test accept k (x :: r)

structure Pattern (n : Nat) (p : Nat → Nat) : Prop where
  size : 5 ≤ n
  odd : n % 2 = 1
  start : p 0 = 0 ∧ p 1 = 0 ∧ p 2 = 1
  final : p (n-1) = 0
  period : p n = p 0
  bound : ∀ i, p i ≤ 5
  unique : ∀ i j, i < n → j < n → p i ≠ 0 → p i = p j → i = j
  joins : ∀ i, 2 ≤ i → i+1 < n → allowed 5 (p (i+1)) (p i) = true
  window : ∀ i, i+3 ≤ n → blocked 5 (p (i+3)) (p (i+2)) (p (i+1)) (p i) = true

namespace Pattern
variable {n i : Nat} {p : Nat → Nat} (P : Pattern n p)
include P

theorem next (hi : 3 ≤ i) (hi' : i < n) : step 5 (back p i) (p i) = true := by
  have fresh : (p i == 0 || !(back p i).contains (p i)) = true := by
    by_cases z : p i = 0
    · simp [z]
    have no : p i ∉ back p i := by
      rw [mem_back]
      rintro ⟨j,hj,eq⟩
      exact (Nat.ne_of_gt hj) (P.unique i j hi' (by omega) z eq.symm)
    simp [no]
  -- A definitional equality on a known prefix avoids regenerating
  -- the private splitters for Dense.step from Packing.Sequence.
  have step_cons (a b c x : Nat) (r : Word) : step 5 (a :: b :: c :: r) x =
      ((x == 0 || !(a :: b :: c :: r).contains x) && allowed 5 x a &&
        blocked 5 x a b c) := rfl
  obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3,by omega⟩
  rw [back_succ,back_succ,back_succ] at fresh ⊢
  rw [step_cons,fresh,Bool.true_and,Bool.and_eq_true]
  exact ⟨P.joins (k+2) (by omega) hi',P.window k (by omega)⟩

theorem last : finish (back p n) = true := by
  have hn := P.size
  have odd := P.odd
  have h := P.window (n-3) (by omega)
  rw [show n-3+3 = n by omega,P.period,P.start.1,show n-3+2 = n-1 by omega,
    show n-3+1 = n-2 by omega] at h
  rw [back_three _ _ (by omega)]
  rw [P.final] at h
  simp [finish,back,h,P.final]
  omega

theorem valid {accept : Word → Bool} {k : Nat} (hi : 3 ≤ i) (le : i ≤ n)
    (ok : test accept k (back p i) = true) : accept (back p n).reverse = true := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    rw [test,Bool.and_eq_true] at ok
    by_cases eq : i = n
    · simpa [eq,P.last] using ok.1
    apply ih (i := i+1) (by omega) (by omega)
    have v := List.all_eq_true.mp ok.2 (p i) (List.mem_range.mpr (by have := P.bound i; omega))
    simpa [back_succ,P.next hi (by omega : i < n)] using v

end Pattern

def words : List Word :=
  [[0,0,1,3,0],
   [0,0,1,3,0,4,2,5,0],
   [0,0,1,3,0,5,2,4,0],
   [0,0,1,3,5,0,2,4,0],
   [0,0,1,3,5,0,4,2,0],
   [0,0,1,3,5,2,0],
   [0,0,1,4,0],
   [0,0,1,4,0,2,5,3,0],
   [0,0,1,4,0,3,5,2,0],
   [0,0,1,4,2,0,3,5,0],
   [0,0,1,4,2,0,5,3,0],
   [0,0,1,4,2,5,0]]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem checked : test words.contains 10 [1,0,0] = true := by
  decide +kernel

theorem Pattern.words_mem {n : Nat} {p : Nat → Nat} (P : Pattern n p) :
    (List.range n).map p ∈ words := by
  have t : back p 3 = [1,0,0] := by
    rw [show back p 3 = [p 2,p 1,p 0] by rfl,P.start.1,P.start.2.1,P.start.2.2]
  have h := P.valid (accept := words.contains) (k := 10) (i := 3) (by decide)
    (by have := P.size; omega) (t.symm ▸ checked)
  simpa [back] using h

#print axioms Pattern.words_mem
end Packing.Gaps
end

/- 49. Network/Triangle.lean -/
section
/-! An exposed triangle with equally colored attachments. This is the
only kind of triangle contraction needed in the formal proof. -/
namespace Network.Net
variable {V E : Type} (G : Net V E)

structure Triangle where
  x : V
  y : V
  z : V
  a : E
  b : E
  c : E
  p : E
  q : E
  r : E
  u : V
  v : V
  w : V
  yz : G.Join y a z
  zx : G.Join z b x
  xy : G.Join x c y
  xs : G.Star x b c p
  ys : G.Star y c a q
  zs : G.Star z a b r
  xu : G.Join x p u
  yv : G.Join y q v
  zw : G.Join z r w
  separate : u ≠ v ∧ u ≠ w ∧ v ≠ w

variable {G} {e : E} {s t : V}

theorem Join.interior (j : G.Join s e t) {R : V → Prop} (a : R s) (b : R t) :
    G.Interior R e := by
  intro x i
  rcases j.all i with rfl | rfl <;> assumption

theorem Join.apart {d : E} (j : G.Join s e t) (k : G.Join s d t) (ne : e ≠ d) : False :=
  ne (j.same k)

theorem Join.diff {d : E} {z : V} (j : G.Join s e t) (k : G.Join s d z)
    (ne : e ≠ d) : t ≠ z := by
  intro h
  subst z
  exact j.apart k ne

theorem Join.disjoint {d : E} {u v : V} (j : G.Join s e t) (k : G.Join u d v)
    (h : s ≠ u) (i : t ≠ u) : e ≠ d := by
  rintro rfl
  exact (j.all k.left).elim h.symm i.symm

namespace Triangle
variable (T : G.Triangle)

def region (s : V) := s = T.x ∨ s = T.y ∨ s = T.z

theorem xR : T.region T.x := .inl rfl
theorem yR : T.region T.y := .inr (.inl rfl)
theorem zR : T.region T.z := .inr (.inr rfl)
theorem uO : ¬T.region T.u := by
  rintro (h|h|h)
  · exact T.xu.ne h.symm
  · exact T.xy.diff T.xu T.xs.mr h.symm
  · exact T.zx.rev.diff T.xu T.xs.lr h.symm
theorem vO : ¬T.region T.v := by
  rintro (h|h|h)
  · exact T.xy.rev.diff T.yv T.ys.lr h.symm
  · exact T.yv.ne h.symm
  · exact T.yz.diff T.yv T.ys.mr h.symm
theorem wO : ¬T.region T.w := by
  rintro (h|h|h)
  · exact T.zx.diff T.zw T.zs.mr h.symm
  · exact T.yz.rev.diff T.zw T.zs.lr h.symm
  · exact T.zw.ne h.symm
theorem intA : G.Interior T.region T.a := T.yz.interior T.yR T.zR
theorem intB : G.Interior T.region T.b := T.zx.interior T.zR T.xR
theorem intC : G.Interior T.region T.c := T.xy.interior T.xR T.yR
theorem outP : ¬ G.Interior T.region T.p := fun h => T.uO (h _ T.xu.right)
theorem outQ : ¬ G.Interior T.region T.q := fun h => T.vO (h _ T.yv.right)
theorem outR : ¬ G.Interior T.region T.r := fun h => T.wO (h _ T.zw.right)

theorem tripod : G.Tripod T.region T.x T.p T.q T.r T.u T.v T.w where
  center := T.xR
  live := by
    rintro _ (rfl|rfl|rfl)
    · exact ⟨_,T.xs.l⟩
    · exact ⟨_,T.ys.l⟩
    · exact ⟨_,T.zs.l⟩
  full := by
    rintro _ (rfl|rfl|rfl)
    · exact T.xs.not_leaf
    · exact T.ys.not_leaf
    · exact T.zs.not_leaf
  distinct := ⟨T.xu.disjoint T.yv T.xy.ne (fun h => T.uO (.inr (.inl h))),
    T.xu.disjoint T.zw T.zx.ne.symm (fun h => T.uO (.inr (.inr h))),
    T.yv.disjoint T.zw T.yz.ne (fun h => T.vO (.inr (.inr h)))⟩
  tips := T.separate
  ne := ⟨T.xu.ne.symm,fun h => T.vO (.inl h),fun h => T.wO (.inl h)⟩
  first := T.xu.leg T.xR
  second := T.yv.leg T.yR
  third := T.zw.leg T.zR
  covers := by
    rintro u t _ h i (rfl|rfl|rfl) j
    · rcases T.xs.all t j with rfl | rfl | he
      · exact False.elim (h (T.intB _ i))
      · exact False.elim (h (T.intC _ i))
      · exact .inl he
    · rcases T.ys.all t j with rfl | rfl | he
      · exact False.elim (h (T.intC _ i))
      · exact False.elim (h (T.intA _ i))
      · exact .inr (.inl he)
    · rcases T.zs.all t j with rfl | rfl | he
      · exact False.elim (h (T.intA _ i))
      · exact False.elim (h (T.intB _ i))
      · exact .inr (.inr he)

noncomputable abbrev fan := T.tripod.fan
noncomputable abbrev reduced := T.fan.graph

theorem smaller (N : Catalog V) : T.reduced.order N < G.order N :=
  T.tripod.smaller N T.yR T.xy.ne.symm (fun h => T.uO (h ▸ T.yR))
    T.yv.ne (fun h => T.wO (h ▸ T.yR))

end Triangle
end Network.Net
end

/- 50. Network/TriangleColor.lean -/
section
/-! Lifting a solution through a triangle, and pushing a defective
triangle through the contraction at no increase in cost. -/
namespace Network.Net

open Hue
variable {V E : Type} {G : Net V E}
  {f : Paint E} {x : V} {e d s : E} {a b c : Hue}

def Allows (t : Option Hue) (a : Hue) := t = some a ∨ t = none

theorem Packing.other_color (p : G.Packing f) (i : G.I x e) (j : G.I x d)
    (ne : e ≠ d) (h : f e = none) : ∃ a, f d = some a := by
  cases hd : f d with
  | some a => exact ⟨_,rfl⟩
  | none => exact False.elim ((p.2 e h x i).2.2 _ hd ne _ j (.inl rfl))

theorem Star.extend (t : G.Star x e d s) (p : G.Packing f) :
    ∃ a b c, Tri a b c ∧ Allows (f e) a ∧ Allows (f d) b ∧ Allows (f s) c := by
  cases he : f e with
  | none =>
    obtain ⟨b,hb⟩ := p.other_color t.l t.m t.lm he
    obtain ⟨c,hc⟩ := p.other_color t.l t.r t.lr he
    have h := complete (p.1.diff t.m t.r t.mr hb hc)
    exact ⟨_,b,c,h.rotate.rotate,.inr rfl,.inl hb,.inl hc⟩
  | some a =>
    cases hd : f d with
    | none =>
      obtain ⟨c,hc⟩ := p.other_color t.m t.r t.mr hd
      have h := complete (p.1.diff t.l t.r t.lr he hc)
      exact ⟨a,_,c,h.flip,.inl rfl,.inr rfl,.inl hc⟩
    | some b =>
      have h := p.1.diff t.l t.m t.lm he hd
      cases hs : f s with
      | none => exact ⟨a,b,_,complete h,.inl rfl,.inl rfl,.inr rfl⟩
      | some c =>
        exact ⟨a,b,c,⟨h,p.1.diff t.l t.r t.lr he hs,p.1.diff t.m t.r t.mr hd hs⟩,
          .inl rfl,.inl rfl,.inl rfl⟩

theorem Star.allow (h : G.Star x e d s) (he : f e = some a) (hd : f d = some b)
    (hs : Allows (f s) c) (t : Tri a b c) : G.ProperAt f x := by
  intro l m z il im hl hm
  obtain ⟨ab,ac,bc⟩ := t
  have := h.all l il
  have := h.all m im
  unfold Allows at hs
  grind

namespace Triangle
variable (T : G.Triangle)

theorem leaf_out (leaf : G.Leaf x) : ¬T.region x := by
  rintro (rfl|rfl|rfl)
  · exact T.xs.not_leaf leaf
  · exact T.ys.not_leaf leaf
  · exact T.zs.not_leaf leaf

theorem lift_details (M : Catalog E) (p : T.reduced.Packing f) :
    ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f ∧ G.Pinned f g ∧
      ∀ d, g d = none → ¬G.Interior T.region d ∧ f d = none := by
  classical
  obtain ⟨a,b,c,tri,ha,hb,hc⟩ := T.tripod.star.extend p
  let g := fun e => if G.Interior T.region e then
    some (if e = T.a then a else if e = T.b then b else c) else f e
  have keep : ∀ ⦃e⦄, ¬G.Interior T.region e → g e = f e := fun _ h => if_neg h
  have ga : g T.a = some a := by simp [g,T.intA]
  have gb : g T.b = some b := by simp [g,T.intB,T.zs.lm.symm]
  have gc : g T.c = some c := by simp [g,T.intC,T.xs.lm.symm,T.ys.lm]
  have filled : ∀ ⦃e⦄, G.Interior T.region e → g e ≠ none := by
    intro e h
    simp [g,h]
  have P : G.Patch T.region f g 0 := by
    refine ⟨keep,?_,⟨[],Nat.le_refl _,fun _ h m => False.elim (filled h m)⟩,
      fun _ h m => False.elim (filled h m),fun _ _ h m => False.elim (filled h m)⟩
    rintro v (rfl|rfl|rfl)
    · exact T.xs.allow gb gc ((keep T.outP).symm ▸ ha) tri.rotate
    · exact T.ys.allow gc ga ((keep T.outQ).symm ▸ hb) tri.rotate.rotate
    · exact T.zs.allow ga gb ((keep T.outR).symm ▸ hc) tri
  refine ⟨g,T.fan.lift p P (fun _ _ h m => False.elim (filled h m)),P.increase M,?_,?_⟩
  · exact fun _ _ i leaf => keep (outer i (T.leaf_out leaf))
  intro d hd
  have out := fun i => filled (e := d) i hd
  exact ⟨out,(keep out).symm.trans hd⟩

theorem lift (M : Catalog E) (p : T.reduced.Packing f) :
    ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f ∧ G.Pinned f g := by
  obtain ⟨g,pg,le,pin,_⟩ := T.lift_details M p
  exact ⟨g,pg,le,pin⟩

/-- Projection after a switch on a link or at a shared center. Discard
the third arm, which cannot have a leaf at its far end. -/
theorem project_pinned (M : Catalog E) (pf : G.Proper f) (hole : f T.c = none)
    (hp : f T.p = some a) (hq : f T.q = some b) (ne : a ≠ b) (full : ¬G.Leaf T.w) :
    ∃ g, T.reduced.Proper g ∧ M.cost g ≤ M.cost f ∧ G.Pinned f g := by
  have lost : ∀ d ∈ [T.c], G.Interior T.region d ∧ f d = none := by
    simpa using And.intro T.intC hole
  have out : G.OutsideProper T.region f := fun x _ => pf.atV x
  obtain ⟨g,pg,le,same⟩ := T.fan.drop_arm M [T.c] (by simp) lost out
    (fun _ _ => id) (s := T.r) (fun _ h => h) hp hq ne
  refine ⟨g,pg,Nat.le_of_add_le_add_right le,?_⟩
  intro v e i leaf
  apply same e (outer i (T.leaf_out leaf))
  rintro rfl
  exact full (((T.zw.all i).resolve_left (fun h => T.leaf_out leaf (h.symm ▸ T.zR))) ▸ leaf)

/-- A defect is lost inside. The three arms start in the same color.
Separating the triangle before an interchange ensures that not all
three arms are on the same two-color path. -/
theorem push (M : Catalog E) (pf : G.Proper f) (hole : f e = none)
    (inside : G.Interior T.region e)
    (hp : f T.p = some a) (hq : f T.q = some a) (hr : f T.r = some a) :
    ∃ g, T.reduced.Proper g ∧ M.cost g ≤ M.cost f := by
  classical
  let b := if a = X then Y else X
  have ne : b ≠ a := by cases a <;> simp [b]
  let u := fun d => if G.Interior T.region d then none else f d
  have old : ∀ d t, u d = some t → f d = some t := by
    intro d t h
    unfold u at h
    split at h
    · contradiction
    · exact h
  have pu : G.Proper u := fun _ _ _ _ i j h k => pf i j (old _ _ h) (old _ _ k)
  have up : u T.p = some a := by simp [u,T.outP,hp]
  have uq : u T.q = some a := by simp [u,T.outQ,hq]
  have ur : u T.r = some a := by simp [u,T.outR,hr]
  have ua : u T.a = none := by simp [u,T.intA]
  have ub : u T.b = none := by simp [u,T.intB]
  have uc : u T.c = none := by simp [u,T.intC]
  have tipX : G.Tip u a b T.x :=
    .inr (T.xs.missing (by simp [ub]) (by simp [uc]) (by simp [up,ne.symm]))
  have tipY : G.Tip u a b T.y :=
    .inr (T.ys.missing (by simp [uc]) (by simp [ua]) (by simp [uq,ne.symm]))
  have tipZ : G.Tip u a b T.z :=
    .inr (T.zs.missing (by simp [ua]) (by simp [ub]) (by simp [ur,ne.symm]))
  let P := G.Reach u a b T.x
  let v := G.interchange u a b P
  have close : G.Closed u a b P := reach_closed _ _ _ _ _
  have pv : G.Proper v := interchange_proper close pu
  have vp : v T.p = some b := by
    unfold v
    rw [interchange_in T.xu.left (Reach.self _ _ _ _ _),up]
    simp
  have out : G.OutsideProper T.region v := fun x _ => pv.atV x
  have keep : ∀ d, ¬G.Interior T.region d → v d = none → f d = none := by
    intro d h m
    have hu : u d = none := interchange_hole.mp m
    simpa [u,h] using hu
  have lost : ∀ d ∈ [e], G.Interior T.region d ∧ f d = none := by
    simpa using And.intro inside hole
  by_cases y : P T.y
  · have z : ¬P T.z := fun h =>
      (two_tips pu y h tipX tipY tipZ T.xy.ne).elim T.zx.ne T.yz.ne.symm
    have vr : v T.r = some a := (interchange_out close T.zw.left z).trans ur
    have arms : ∀ t, T.fan.arm t → t = T.p ∨ t = T.r ∨ t = T.q := by
      intro t h
      exact h.imp_right Or.symm
    obtain ⟨g,pg,le,_⟩ := T.fan.drop_arm M [e] (by simp) lost out keep arms vp vr ne
    exact ⟨g,pg,Nat.le_of_add_le_add_right le⟩
  · have vq : v T.q = some a := (interchange_out close T.yv.left y).trans uq
    obtain ⟨g,pg,le,_⟩ := T.fan.drop_arm M [e] (by simp) lost out keep
      (s := T.r) (fun _ h => h) vp vq ne
    exact ⟨g,pg,Nat.le_of_add_le_add_right le⟩

#print axioms push
#print axioms lift
end Triangle
end Network.Net
end

/- 51. Network/Short.lean -/
section
/-! Extract the triangle to be contracted from a short alternating cycle. -/
namespace Network.Net
variable {V E C : Type} {G : Net V E} {S : G.State C}

namespace Family
variable (A : Family S)

theorem out_inj (k : C) : Function.Injective (A.ring k).out := by
  intro i j eq
  have a := (A.ring k).arm i
  rw [eq] at a
  exact (A.ring k).inj (A.unique_source a ((A.ring k).arm j))

/-- Turn any triangular ring into a contraction, placing i first. -/
noncomputable def trinode (k : C) (small : ¬5 ≤ (A.ring k).n) (i : (A.ring k).Pos) :
    G.Triangle := by
  let R := A.ring k
  have sz : R.n = 3 := by
    obtain ⟨m,hm⟩ := R.odd
    have := R.size
    change ¬ 5 ≤ R.n at small
    omega
  have eq : R.next (R.next i) = R.prev i := by
    apply Fin.ext
    simp only [Wheel.next_val,Wheel.prev_val]
    change R.toWheel.n = 3 at sz
    split <;> split <;> split <;> omega
  let j := R.next i
  let l := R.prev i
  have nxt : R.next j = l := eq
  have last : R.next l = i := R.np i
  have yz : G.Join (R.v j) (R.arc j) (R.v l) := by simpa [nxt] using R.join j
  have zx : G.Join (R.v l) (R.arc l) (R.v i) := by simpa [last] using R.join l
  have ys : G.Star (R.v j) (R.arc i) (R.arc j) (R.spoke j) := by
    simpa [j] using R.star j
  have zs : G.Star (R.v l) (R.arc j) (R.arc l) (R.spoke l) := by
    have prev : R.prev l = j := by rw [←nxt,R.pn]
    simpa [prev] using R.star l
  have diff : ∀ u v : R.Pos, R.v u ≠ R.v v → R.out u ≠ R.out v :=
    fun _ _ ne he => ne (congrArg R.v (A.out_inj k he))
  let T : G.Triangle := ⟨R.v i,R.v j,R.v l,R.arc j,R.arc l,R.arc i,
    R.spoke i,R.spoke j,R.spoke l,R.out i,R.out j,R.out l,yz,zx,R.join i,
    R.star i,ys,zs,R.outer i,R.outer j,R.outer l,
    diff _ _ (R.join i).ne,diff _ _ zx.ne.symm,diff _ _ yz.ne⟩
  exact T

/-- Without pinned leaf colors all three spokes may be interchanged.
This also handles triangles with no links or shared centers. -/
theorem short_any (M : Catalog E) (cost : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f)
    (k : C) (small : ¬5 ≤ (A.ring k).n) :
    ∃ T : G.Triangle, ∃ g, T.reduced.Proper g ∧ M.cost g ≤ M.cost S.f := by
  let i := (A.ring k).first
  let T := A.trinode k small i
  obtain ⟨U,pt,gap,_⟩ := A.initial.rotate k i
  have blank : U.f T.c = none := (congrArg U.f gap.symm).trans (U.uncolored k)
  have run := pt.runs k
  obtain ⟨g,pg,le⟩ := T.push M U.proper blank T.intC
    (run.spoke_color i) (run.spoke_color ((A.ring k).next i))
    (run.spoke_color ((A.ring k).prev i))
  exact ⟨T,g,pg,Nat.le_trans le (cost U)⟩

theorem short (M : Catalog E) (cost : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f)
    (k : C) (active : A.Interacts k) (small : ¬ 5 ≤ (A.ring k).n) :
    ∃ T : G.Triangle, ∃ g, T.reduced.Proper g ∧ M.cost g ≤ M.cost S.f ∧ G.Pinned S.f g := by
  let R := A.ring k
  obtain ⟨x,m,touch⟩ := active
  have on' : R.On x := by
    rcases touch with ⟨_,_,arm,_⟩|⟨_,_,arm,_⟩ <;> exact arm.1
  obtain ⟨i,rfl⟩ := on'
  let j := R.next i
  let l := R.prev i
  let last : R.next l = i := R.np i
  let T := A.trinode k small i
  have full : ¬ G.Leaf (R.out l) := by
    intro leaf
    have mark : A.Mark k (R.v l) := ⟨_,R.arm l,leaf⟩
    have side : R.Side (R.v l) (R.v i) := by simpa [last] using R.side l
    exact touch.elim (mark.no_direct side) (mark.no_shared side)
  have changed : ∃ (U : G.State C) (B : Family U), A.AtSpoke U k (R.v i) (R.v j) ∧
      (B.ring k).Arm (R.v i) (R.out i) ∧ B.hue k ≠ A.hue k := by
    rcases touch with d | p
    · obtain ⟨b,h⟩ := another (A.hue k)
      obtain ⟨U,B,t,_,_,keep,_⟩ := d.turn (R.side i) h
      exact ⟨U,B,keep,t.arm _ (R.arm i),by rw [t.hue]; exact h.symm⟩
    · obtain ⟨U,B,t,_,keep,_⟩ := p.turn (R.side i)
      exact ⟨U,B,keep,t.arm _ (R.arm i),by rw [t.hue]; exact p.hue.symm⟩
  obtain ⟨U,B,keep,arm,diff⟩ := changed
  have hole : U.f T.c = none := (congrArg U.f ((R.join i).same keep.hole)).trans (U.uncolored k)
  have hp : U.f T.p = some (B.hue k) := arm.hue (B.runs k) T.xu
  have hq := keep.other _ _ _ T.xy.ne.symm (R.arm j) (R.outer j)
  obtain ⟨g,pg,le,pin⟩ := T.project_pinned M U.proper hole hp hq diff full
  exact ⟨T,g,pg,Nat.le_trans le (cost U),keep.pin.trans pin⟩

theorem long_or_triangle (M : Catalog E)
    (cost : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f) :
    A.Long ∨ ∃ T : G.Triangle, ∃ g, T.reduced.Proper g ∧ M.cost g ≤ M.cost S.f ∧ G.Pinned S.f g := by
  by_cases h : A.Long
  · exact .inl h
  right
  apply Classical.byContradiction
  exact fun no => h (fun k t => Classical.byContradiction fun small => no (A.short M cost k t small))

#print axioms long_or_triangle
end Family
end Network.Net
end

/- 52. Network/Expansion.lean -/
section
/-! Check the indexing of triangle expansions against the actual incidence
construction, including the symmetry used to put the split vertex at 0. -/
namespace Packing.Local

theorem andTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  by simpa only [Bool.and_eq_true] using h

def renameOK (n : Nat) (src dst : Graph) (p : Nat → Nat) :=
  (List.range n).all fun i => decide (p i < n) &&
    (List.range n).all fun j =>
      (p i != p j || i == j) && (!(src.contains (edge i j)) || dst.contains (edge (p i) (p j)))

def moveTo (k j : Nat) : Nat :=
  if k < 5 then
    if j < 5 then (j+k)%5 else 5+(j+2*k)%5
  else if j < 5 then 5+(j+k)%5 else (3*k+10-j)%5

def corner (n x i : Nat) : Bool := i == x || decide (n ≤ i)
def seat (n : Nat) (g : Graph) (x i : Nat) : Nat :=
  (nbrs n g x)[if i = x then 0 else i+1-n]?.getD n

def fitsSplit (n : Nat) (g : Graph) (x : Nat) (h : Graph) :=
  let c := corner n x
  let p := seat n g x
  (List.range (n+2)).all fun i =>
    (if c i then decide (p i < n) && g.contains (edge x (p i))
     else decide (i < n) && i != x) &&
    (List.range (n+2)).all fun j =>
      (!(c i && c j) || p i != p j || i == j) &&
      (!h.contains (edge i j) ||
        if c i then (if c j then i != j else p i == j)
        else (if c j then p j == i else g.contains (edge i j)))

set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

theorem transitive : ((List.range 10).all fun i =>
    moveTo i 0 == i && renameOK 10 P P (moveTo i)) = true := by decide +kernel

theorem splitP : fitsSplit 10 P 0 T = true := by decide +kernel

theorem splitT : ((List.range 12).all fun i =>
    fitsSplit 12 T i (expand T 12 i) && full 14 (expand T 12 i)) = true := by decide +kernel

end Packing.Local

namespace Network.Net
open Packing.Local
variable {V E : Type} {G : Net V E} {g h : Graph} {n i j : Nat} {x y : V}

def Model.rename (U : G.Model n h) (p : Nat → Nat) (ok : renameOK n g h p = true) :
    G.Model n g := by
  have bound : ∀ i, i < n → p i < n := by
    intro i hi
    exact of_decide_eq_true (andTrue (List.all_eq_true.mp ok i (List.mem_range.mpr hi))).1
  have both := fun i hi j hj => andTrue
    (List.all_eq_true.mp (andTrue
      (List.all_eq_true.mp ok i (List.mem_range.mpr hi))).2 j (List.mem_range.mpr hj))
  refine ⟨fun i => U.v (p i),?_,?_⟩
  · intro i j hi hj eq
    have same := U.inj (bound i hi) (bound j hj) eq
    have r := (both i hi j hj).1
    simpa [same] using r
  · intro i j hi hj e
    have r := (both i hi j hj).2
    apply U.preserve (bound i hi) (bound j hj)
    simpa [e] using r

theorem Model.at_zero (U : G.Model 10 P) (hi : i < 10) :
    ∃ W : G.Model 10 P, W.v 0 = U.v i := by
  obtain ⟨val,ok⟩ := andTrue (List.all_eq_true.mp transitive i (List.mem_range.mpr hi))
  exact ⟨U.rename _ ok,congrArg U.v (beq_iff_eq.mp val)⟩

namespace Triangle
variable (D : G.Triangle)

theorem removed (r : D.region x) (h : x ≠ D.x) : ¬D.reduced.Live x := by
  rintro ⟨e,j⟩
  obtain ⟨a,k⟩ := D.fan.at_tip r h j
  have := D.tripod.part a
  change x = Tripod.tip D.p D.q D.u D.v D.w e at k
  rcases this with ⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩
  · exact D.uO ((k.trans eq) ▸ r)
  · exact D.vO ((k.trans eq) ▸ r)
  · exact D.wO ((k.trans eq) ▸ r)

theorem neighbors (a : D.reduced.Adj D.x x) : x = D.u ∨ x = D.v ∨ x = D.w := by
  obtain ⟨e,j⟩ := a
  have ar := D.fan.at_b.mp j.left
  have k := ((D.fan.arm_ends ar).mp j.right).resolve_left j.ne.symm
  change x = Tripod.tip D.p D.q D.u D.v D.w e at k
  have := D.tripod.part ar
  grind

noncomputable def anchor (x : V) : V := by
  classical exact if x = D.u then D.x else if x = D.v then D.y else D.z

theorem anchor_info (a : D.reduced.Adj D.x x) :
    D.region (D.anchor x) ∧ G.Adj (D.anchor x) x := by
  obtain ⟨uv,uw,vw⟩ := D.separate
  rcases D.neighbors a with rfl|rfl|rfl
  · simpa [anchor] using And.intro D.xR (show G.Adj D.x D.u from ⟨_,D.xu⟩)
  · simpa [anchor,uv.symm] using And.intro D.yR (show G.Adj D.y D.v from ⟨_,D.yv⟩)
  · simpa [anchor,uw.symm,vw.symm] using And.intro D.zR (show G.Adj D.z D.w from ⟨_,D.zw⟩)

theorem anchor_inj (a : D.reduced.Adj D.x x) (b : D.reduced.Adj D.x y)
    (eq : D.anchor x = D.anchor y) : x = y := by
  have hx := D.neighbors a
  have hy := D.neighbors b
  have xy := D.xy.ne
  have yz := D.yz.ne
  have zx := D.zx.ne
  unfold anchor at eq
  grind

theorem adjacent (h : D.region x) (k : D.region y) (ne : x ≠ y) : G.Adj x y := by
  rcases h with rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl
  · contradiction
  · exact ⟨_,D.xy⟩
  · exact ⟨_,D.zx.rev⟩
  · exact ⟨_,D.xy.rev⟩
  · contradiction
  · exact ⟨_,D.yz⟩
  · exact ⟨_,D.zx⟩
  · exact ⟨_,D.yz.rev⟩
  · contradiction

theorem exterior_adj (hx : ¬D.region x) (hy : ¬D.region y)
    (a : D.reduced.Adj x y) : G.Adj x y := by
  obtain ⟨e,j⟩ := a
  exact ⟨e,(D.fan.outside hx).mp j.left,(D.fan.outside hy).mp j.right,j.ne⟩

end Triangle
end Network.Net
end

/- 53. Packing/Book.lean -/
section
-- Generated by src/export_all.py. Only data. Checked in Network.Tests.
namespace Packing.Local
abbrev Book := List (List Nat × List Entry)

def part5_5_0 : Book := [
  ([1,0,2,5,3],[([],.reduce,[1,2,0,3,2,2,0,2,0,1,0,1,2,1])]),
  ([1,0,5,2,4],[([],.reduce,[1,2,0,3,2,1,0,2,0,2,0,1,2,1])]),
  ([1,3,0,2,4],[([],.reduce,[0,1,2,1,2,2,3,1,2,0,1,2,0,0])]),
  ([1,3,5,0,4],[([],.reduce,[2,1,2,1,0,0,2,1,3,2,1,0,0,2])]),
  ([1,3,5,2,0],[([],.reduce,[2,3,0,2,1,2,0,2,0,1,0,1,2,1])]),
  ([1,3,5,2,4],[([],.P,[0,4,3,2,1,5,9,8,7,6])]),
  ([1,4,0,5,3],[([],.reduce,[0,1,2,1,2,0,2,1,3,2,1,2,0,0])]),
  ([1,4,2,0,3],[([],.reduce,[2,1,2,1,0,2,3,1,2,0,1,0,0,2])])]
def part5_5_1 : Book := [
  ([1,4,2,5,0],[([],.reduce,[2,3,0,2,1,1,0,2,0,2,0,1,2,1])]),
  ([1,4,2,5,3],[([],.P,[5,9,8,7,6,0,4,3,2,1])])]
def book5_5 : Book := part5_5_0 ++ part5_5_1

def part5_7_0 : Book := [
  ([1,3,5,2,6],[([],.ordinary,[2,0,1,0,1,1,0,2,1,0,1,2,0,1,2,2,2]),
    ([(8,11)],.ordinary,[2,0,1,0,1,1,0,2,1,0,1,2,0,1,2,2,2,0])]),
  ([1,3,5,7,4],[([],.ordinary,[0,2,1,0,1,1,2,0,1,2,1,0,2,1,0,2,2]),
    ([(6,10)],.ordinary,[0,2,1,0,1,1,2,0,1,2,1,0,2,1,0,2,2,0])]),
  ([1,3,6,2,4],[([],.reduce,[3,0,1,0,2,0,1,0,2,1,0,2,1,2,2,2,1]),
    ([(9,11)],.T,[9,8,7,6,5,2,3,4,0,1,11,10])]),
  ([1,3,6,2,5],[([],.ordinary,[2,0,1,0,1,1,0,2,1,0,1,2,0,1,2,2,2]),
    ([(8,11)],.ordinary,[2,0,1,0,1,1,0,2,1,0,1,2,0,1,2,2,2,0])])]
def part5_7_1 : Book := [
  ([1,3,7,2,5],[([],.reduce,[3,2,1,0,1,0,1,2,1,0,2,1,2,0,0,2,2]),
    ([(8,10)],.T,[10,11,5,6,7,4,3,2,1,0,8,9])]),
  ([1,3,7,4,6],[([],.ordinary,[1,0,1,0,2,2,1,0,1,2,0,1,0,2,2,2,1]),
    ([(6,9)],.ordinary,[1,0,1,0,2,2,1,0,1,2,0,1,0,2,2,2,1,0])]),
  ([1,4,2,6,3],[([],.reduce,[2,0,1,0,3,0,1,0,2,1,0,2,1,1,2,2,2]),
    ([(9,11)],.T,[9,8,7,6,5,3,2,1,0,4,11,10])]),
  ([1,4,2,7,5],[([],.ordinary,[1,0,2,1,0,0,2,1,0,1,2,1,2,2,1,0,2]),
    ([(7,10)],.ordinary,[1,0,2,1,0,0,2,1,0,1,2,1,2,2,1,0,2,0])])]
def part5_7_2 : Book := [
  ([1,4,6,2,5],[([],.ordinary,[0,2,1,0,1,0,1,2,0,1,2,1,2,1,0,2,2]),
    ([(7,11)],.ordinary,[0,2,1,0,1,0,1,2,0,1,2,1,2,1,0,2,2,0])]),
  ([1,4,6,3,5],[([],.reduce,[0,3,2,0,1,1,2,0,1,0,2,0,2,2,1,1,2]),
    ([(6,11)],.T,[6,7,8,9,10,0,4,3,2,1,11,5])]),
  ([1,4,7,2,5],[([],.ordinary,[1,0,2,1,0,1,2,1,0,1,2,0,2,2,1,0,2]),
    ([(7,10)],.ordinary,[1,0,2,1,0,1,2,1,0,1,2,0,2,2,1,0,2,0])]),
  ([1,4,7,2,6],[([],.reduce,[0,1,0,2,3,0,2,1,0,2,0,1,2,2,2,1,1]),
    ([(7,9)],.T,[7,6,5,11,10,1,2,3,4,0,9,8])])]
def part5_7_3 : Book := [
  ([1,4,7,3,5],[([],.ordinary,[1,0,1,2,0,1,2,1,0,2,1,0,2,2,2,0,1]),
    ([(6,10)],.ordinary,[1,0,1,2,0,1,2,1,0,2,1,0,2,2,2,0,1,0])]),
  ([1,4,7,3,6],[([],.ordinary,[1,0,1,0,2,2,1,0,1,2,0,1,0,2,2,2,1]),
    ([(6,9)],.ordinary,[1,0,1,0,2,2,1,0,1,2,0,1,0,2,2,2,1,0])]),
  ([1,4,7,5,3],[([],.ordinary,[1,0,1,2,0,1,2,0,1,2,1,0,2,2,2,0,1]),
    ([(6,10)],.ordinary,[1,0,1,2,0,1,2,0,1,2,1,0,2,2,2,0,1,0])]),
  ([1,5,2,4,6],[([],.ordinary,[1,0,1,2,0,0,1,2,1,0,2,1,2,2,2,0,1]),
    ([(7,11)],.ordinary,[1,0,1,2,0,0,1,2,1,0,2,1,2,2,2,0,1,0])])]
def part5_7_4 : Book := [
  ([1,5,2,6,3],[([],.ordinary,[1,0,1,0,2,1,0,2,1,0,1,2,0,2,2,2,1]),
    ([(8,11)],.ordinary,[1,0,1,0,2,1,0,2,1,0,1,2,0,2,2,2,1,0])]),
  ([1,5,2,6,4],[([],.ordinary,[1,0,1,2,0,0,1,2,0,1,2,1,2,2,2,0,1]),
    ([(7,11)],.ordinary,[1,0,1,2,0,0,1,2,0,1,2,1,2,2,2,0,1,0])]),
  ([1,5,2,7,3],[([],.reduce,[1,0,1,2,3,0,1,2,1,0,2,1,2,2,2,0,0]),
    ([(8,10)],.T,[10,11,5,6,7,1,2,3,4,0,8,9])]),
  ([1,5,2,7,4],[([],.ordinary,[1,0,2,1,0,0,2,1,0,1,2,1,2,2,1,0,2]),
    ([(7,10)],.ordinary,[1,0,2,1,0,0,2,1,0,1,2,1,2,2,1,0,2,0])])]
def part5_7_5 : Book := [
  ([1,5,3,6,4],[([],.reduce,[1,3,2,1,0,1,2,1,0,1,2,0,2,2,0,0,2]),
    ([(6,11)],.T,[11,10,9,8,7,0,4,3,2,1,6,5])]),
  ([1,5,3,7,4],[([],.ordinary,[0,2,1,0,1,1,2,1,0,2,1,0,2,1,0,2,2]),
    ([(6,10)],.ordinary,[0,2,1,0,1,1,2,1,0,2,1,0,2,1,0,2,2,0])]),
  ([1,5,7,2,4],[([],.ordinary,[1,0,2,1,0,1,2,1,0,1,2,0,2,2,1,0,2]),
    ([(7,10)],.ordinary,[1,0,2,1,0,1,2,1,0,1,2,0,2,2,1,0,2,0])]),
  ([1,5,7,3,6],[([],.reduce,[2,1,0,1,3,2,1,0,2,1,0,1,0,0,2,2,2]),
    ([(6,8)],.T,[8,9,10,11,5,3,2,1,0,4,6,7])])]
def part5_7_6 : Book := [
  ([1,6,2,5,3],[([],.ordinary,[1,0,1,0,2,1,0,2,1,0,1,2,0,2,2,2,1]),
    ([(8,11)],.ordinary,[1,0,1,0,2,1,0,2,1,0,1,2,0,2,2,2,1,0])]),
  ([1,6,2,7,4],[([],.reduce,[3,2,0,1,0,0,2,1,0,2,0,1,2,1,1,2,2]),
    ([(7,9)],.T,[7,6,5,11,10,4,3,2,1,0,9,8])]),
  ([1,6,3,7,4],[([],.ordinary,[2,0,1,0,1,2,1,0,1,2,0,1,0,1,2,2,2]),
    ([(6,9)],.ordinary,[2,0,1,0,1,2,1,0,1,2,0,1,0,1,2,2,2,0])]),
  ([1,6,3,7,5],[([],.reduce,[3,1,0,1,2,2,1,0,2,1,0,1,0,2,2,2,0]),
    ([(6,8)],.T,[8,9,10,11,5,2,3,4,0,1,6,7])])]
def part5_7_7 : Book := [
  ([1,6,4,2,5],[([],.ordinary,[0,2,1,0,1,0,1,2,1,0,2,1,2,1,0,2,2]),
    ([(7,11)],.ordinary,[0,2,1,0,1,0,1,2,1,0,2,1,2,1,0,2,2,0])]),
  ([1,6,4,7,3],[([],.ordinary,[2,0,1,0,1,2,1,0,1,2,0,1,0,1,2,2,2]),
    ([(6,9)],.ordinary,[2,0,1,0,1,2,1,0,1,2,0,1,0,1,2,2,2,0])])]
def book5_7 : Book := part5_7_0 ++ part5_7_1 ++ part5_7_2 ++ part5_7_3 ++ part5_7_4 ++ part5_7_5 ++ part5_7_6 ++ part5_7_7

def part5_9_0 : Book := [
  ([1,4,8,2,6],[([],.pack,[2,1,2,1,0,3,2,1,2,3,1,2,1,2,1,0,0,0,2]),
    ([(7,9)],.pack,[2,1,0,1,0,0,1,2,1,0,1,2,1,2,1,0,3,2,2,3]),
    ([(7,9),(11,13)],.pack,[2,0,1,0,1,1,0,2,0,1,0,2,0,2,0,1,3,2,2,3,1]),
    ([(7,11)],.pack,[0,1,0,1,2,0,1,0,1,2,1,0,1,2,1,2,2,2,0,2]),
    ([(7,11),(9,13)],.pack,[1,0,1,0,2,1,0,1,0,2,0,1,0,2,0,2,2,2,1,2,1]),
    ([(7,13)],.pack,[2,0,1,2,1,1,2,0,2,1,2,1,0,2,0,1,2,0,0,1]),
    ([(7,13),(9,11)],.pack,[2,0,1,0,1,1,0,2,0,1,0,1,0,2,0,1,2,2,2,1,2]),
    ([(9,11)],.pack,[2,1,0,1,0,0,1,2,1,0,1,0,1,2,1,0,2,2,2,2]),
    ([(9,13)],.pack,[2,1,0,2,0,0,2,1,2,0,2,1,0,2,1,0,2,1,1,1]),
    ([(11,13)],.pack,[2,0,2,1,0,2,1,2,3,1,0,2,0,3,1,1,1,0,2,1])])]
def part5_9_1 : Book := [
  ([1,4,8,3,6],[([],.pack,[2,0,1,2,1,1,2,3,2,1,2,1,3,2,0,1,2,0,0]),
    ([(6,9)],.pack,[2,1,2,1,0,0,2,1,2,0,1,2,1,2,1,0,0,0,2,1]),
    ([(6,9),(11,13)],.pack,[2,1,0,1,0,2,0,1,2,0,1,0,1,0,1,0,2,2,2,1,2]),
    ([(6,11)],.pack,[0,2,1,0,1,0,1,0,2,1,0,1,2,1,2,1,0,2,2,2]),
    ([(6,11),(9,13)],.pack,[1,2,0,1,0,1,0,1,2,0,1,0,2,0,2,0,1,2,2,2,1]),
    ([(6,13)],.pack,[2,0,1,0,1,2,1,0,2,1,2,1,0,1,0,1,2,2,3,3]),
    ([(6,13),(9,11)],.pack,[2,1,0,1,0,2,0,1,2,0,2,0,1,0,1,0,2,2,3,3,1]),
    ([(9,11)],.pack,[2,0,1,2,0,2,1,2,3,0,2,0,1,3,1,1,2,0,1,1]),
    ([(9,13)],.pack,[2,0,2,0,1,1,2,0,2,0,1,2,0,2,0,1,1,1,2,1]),
    ([(11,13)],.pack,[2,0,1,0,1,2,1,0,2,1,0,1,0,1,0,1,2,2,2,2])])]
def part5_9_2 : Book := [
  ([1,5,8,3,6],[([],.pack,[1,2,1,2,0,3,2,1,2,3,2,1,2,1,2,0,0,0,1]),
    ([(6,8)],.pack,[1,0,1,2,0,0,1,2,1,0,2,1,2,1,2,2,3,0,1,3]),
    ([(6,8),(11,13)],.pack,[0,1,0,2,1,1,0,2,0,1,2,0,2,0,2,2,3,1,0,3,1]),
    ([(6,11)],.pack,[2,0,1,2,0,0,2,1,2,0,2,0,1,2,1,1,2,0,1,1]),
    ([(6,11),(8,13)],.pack,[0,1,0,1,2,2,0,1,0,1,2,0,1,0,1,2,2,2,0,1,2]),
    ([(6,13)],.pack,[1,0,1,2,0,0,1,2,1,0,2,1,0,1,2,2,2,0,1,2]),
    ([(6,13),(8,11)],.pack,[0,1,0,2,1,1,0,2,0,1,2,0,1,0,2,2,2,1,0,2,1]),
    ([(8,11)],.pack,[2,1,0,2,1,1,2,0,2,1,2,0,1,2,0,0,2,1,0,1]),
    ([(8,13)],.pack,[1,0,1,0,2,2,1,0,1,0,2,1,0,1,0,2,2,2,1,2]),
    ([(11,13)],.pack,[1,2,0,2,0,1,3,2,1,2,3,0,2,0,2,0,1,1,1,1])])]
def part5_9_3 : Book := [
  ([1,5,8,3,7],[([],.pack,[1,2,1,0,2,2,3,1,2,1,2,3,2,1,0,0,0,2,1]),
    ([(6,8)],.pack,[1,0,1,0,2,1,0,1,0,1,2,0,1,2,0,2,2,2,1,2]),
    ([(6,8),(10,13)],.pack,[0,1,0,1,2,0,1,0,1,0,2,1,0,2,1,2,2,2,0,2,1]),
    ([(6,10)],.pack,[1,0,2,0,2,2,0,2,1,0,2,0,2,1,0,2,1,1,1,1]),
    ([(6,10),(8,13)],.pack,[0,1,0,2,1,0,2,0,1,0,2,1,0,1,2,2,2,1,0,1,2]),
    ([(6,13)],.pack,[1,0,1,0,2,1,0,1,2,1,2,0,1,2,0,3,2,2,1,3]),
    ([(6,13),(8,10)],.pack,[0,1,0,1,2,0,1,0,2,0,2,1,0,2,1,3,2,2,0,3,1]),
    ([(8,10)],.pack,[0,2,1,0,2,3,1,0,2,0,3,2,1,2,1,1,0,2,1,1]),
    ([(8,13)],.pack,[1,0,1,2,0,1,2,1,0,1,2,0,1,0,2,2,2,0,1,2]),
    ([(10,13)],.pack,[0,1,2,1,2,2,1,2,1,0,2,1,2,0,1,2,0,0,0,1])])]
def part5_9_4 : Book := [
  ([1,5,9,3,7],[([],.pack,[0,1,2,1,2,2,1,2,1,3,2,1,2,3,1,2,0,0,0]),
    ([(6,8)],.pack,[0,1,2,0,2,3,0,2,0,1,3,2,1,2,1,2,0,1,1,1]),
    ([(6,8),(10,12)],.pack,[1,0,1,0,2,2,0,2,0,1,0,2,0,1,0,2,2,3,1,1,3]),
    ([(6,10)],.pack,[0,2,0,1,2,2,0,1,2,0,2,1,2,0,1,1,1,2,0,1]),
    ([(6,10),(8,12)],.pack,[2,0,1,0,1,2,0,1,0,2,0,1,0,1,0,1,2,2,2,1,2]),
    ([(6,12)],.pack,[1,2,1,0,2,2,0,1,2,1,2,0,2,1,0,0,0,2,1,1]),
    ([(6,12),(8,10)],.pack,[1,0,1,0,2,2,0,1,0,1,0,2,0,1,0,2,2,2,1,1,2]),
    ([(8,10)],.pack,[0,1,0,1,2,2,1,0,1,0,1,2,1,0,1,2,2,2,0,2]),
    ([(8,12)],.pack,[2,1,0,1,0,2,1,0,1,2,1,0,1,0,1,0,2,2,2,2]),
    ([(10,12)],.pack,[0,1,0,1,2,2,1,2,1,0,1,2,1,0,1,2,2,3,0,3])])]
def part5_9_5 : Book := [
  ([1,6,2,8,4],[([],.pack,[0,1,2,1,2,3,2,1,2,3,1,2,1,2,1,2,0,0,0]),
    ([(7,9)],.pack,[0,1,0,1,2,0,1,2,1,0,1,2,1,2,1,2,2,3,0,3]),
    ([(7,9),(11,13)],.pack,[1,0,1,0,2,1,0,2,0,1,0,2,0,2,0,2,2,3,1,3,1]),
    ([(7,11)],.pack,[2,1,0,1,0,0,1,0,1,2,1,0,1,2,1,0,2,2,2,2]),
    ([(7,11),(9,13)],.pack,[2,0,1,0,1,1,0,1,0,2,0,1,0,2,0,1,2,2,2,2,1]),
    ([(7,13)],.pack,[1,2,1,0,2,1,2,0,2,1,2,1,0,2,0,0,0,2,1,1]),
    ([(7,13),(9,11)],.pack,[1,0,1,0,2,1,0,2,0,1,0,1,0,2,0,2,2,2,1,1,2]),
    ([(9,11)],.pack,[0,1,0,1,2,0,1,2,1,0,1,0,1,2,1,2,2,2,0,2]),
    ([(9,13)],.pack,[0,2,0,1,2,0,2,1,2,0,2,1,0,2,1,1,1,2,0,1]),
    ([(11,13)],.pack,[0,1,2,0,2,2,1,2,3,1,0,2,0,3,1,2,0,1,1,1])])]
def part5_9_6 : Book := [
  ([1,6,3,8,4],[([],.pack,[1,2,1,0,2,1,2,3,2,1,2,1,3,2,0,0,0,2,1]),
    ([(6,9)],.pack,[0,1,2,1,2,0,2,1,2,0,1,2,1,2,1,2,0,0,0,1]),
    ([(6,9),(11,13)],.pack,[0,1,0,1,2,2,0,1,2,0,1,0,1,0,1,2,2,2,0,1,2]),
    ([(6,11)],.pack,[1,0,1,2,0,0,1,0,2,1,0,1,2,1,2,2,2,0,1,2]),
    ([(6,11),(9,13)],.pack,[0,1,0,2,1,1,0,1,2,0,1,0,2,0,2,2,2,1,0,2,1]),
    ([(6,13)],.pack,[1,0,1,0,2,2,1,0,2,1,2,1,0,1,0,3,2,2,1,3]),
    ([(6,13),(9,11)],.pack,[0,1,0,1,2,2,0,1,2,0,2,0,1,0,1,3,2,2,0,3,1]),
    ([(9,11)],.pack,[0,2,1,0,2,2,1,2,3,0,2,0,1,3,1,1,0,2,1,1]),
    ([(9,13)],.pack,[1,0,2,0,2,1,2,0,2,0,1,2,0,2,0,2,1,1,1,1]),
    ([(11,13)],.pack,[1,0,1,0,2,2,1,0,2,1,0,1,0,1,0,2,2,2,1,2])])]
def part5_9_7 : Book := [
  ([1,6,3,8,5],[([],.pack,[1,2,1,2,0,1,2,1,2,3,2,1,2,3,2,0,0,0,1]),
    ([(6,8)],.pack,[1,2,0,2,0,0,2,0,3,2,1,2,3,1,2,0,1,1,1,1]),
    ([(6,8),(11,13)],.pack,[0,1,0,2,1,0,2,0,2,1,0,2,0,1,2,2,3,1,0,1,3]),
    ([(6,11)],.pack,[1,0,1,0,2,1,0,1,2,0,1,0,1,2,0,2,2,2,1,2]),
    ([(6,11),(8,13)],.pack,[0,1,0,1,2,0,1,0,2,1,0,1,0,2,1,2,2,2,0,2,1]),
    ([(6,13)],.pack,[1,0,1,2,0,1,0,1,2,0,1,2,1,0,2,2,2,0,1,2]),
    ([(6,13),(8,11)],.pack,[0,1,0,2,1,0,1,0,2,1,0,2,0,1,2,2,2,1,0,2,1]),
    ([(8,11)],.pack,[2,1,0,2,1,2,1,0,2,1,2,0,2,1,0,0,2,1,0,1]),
    ([(8,13)],.pack,[2,0,1,2,0,2,1,0,2,0,2,1,2,0,1,1,2,0,1,1]),
    ([(11,13)],.pack,[1,0,1,2,0,1,2,1,2,0,1,2,1,0,2,2,3,0,1,3])])]
def part5_9_8 : Book := [
  ([1,7,3,8,5],[([],.pack,[2,0,1,2,1,2,3,1,2,1,2,3,2,1,0,1,2,0,0]),
    ([(6,8)],.pack,[2,0,1,0,1,1,0,1,0,1,2,0,1,2,0,1,2,2,2,2]),
    ([(6,8),(10,13)],.pack,[2,1,0,1,0,0,1,0,1,0,2,1,0,2,1,0,2,2,2,2,1]),
    ([(6,10)],.pack,[2,0,2,0,1,2,0,2,1,0,2,0,2,1,0,1,1,1,2,1]),
    ([(6,10),(8,13)],.pack,[1,2,0,1,0,0,2,0,1,0,2,1,0,1,2,0,1,2,2,1,2]),
    ([(6,13)],.pack,[2,0,1,0,1,1,0,1,2,1,2,0,1,2,0,1,2,2,3,3]),
    ([(6,13),(8,10)],.pack,[2,1,0,1,0,0,1,0,2,0,2,1,0,2,1,0,2,2,3,3,1]),
    ([(8,10)],.pack,[2,0,1,2,0,3,1,0,2,0,3,2,1,2,1,1,2,0,1,1]),
    ([(8,13)],.pack,[0,2,1,0,1,1,2,1,0,1,2,0,1,0,2,1,0,2,2,2]),
    ([(10,13)],.pack,[2,1,2,1,0,2,1,2,1,0,2,1,2,0,1,0,0,0,2,1])])]
def part5_9_9 : Book := [
  ([1,7,3,9,5],[([],.pack,[2,1,2,1,0,2,1,2,1,3,2,1,2,3,1,0,0,0,2]),
    ([(6,8)],.pack,[2,0,2,1,0,3,0,2,0,1,3,2,1,2,1,1,1,0,2,1]),
    ([(6,8),(10,12)],.pack,[2,0,1,0,1,2,0,2,0,1,0,2,0,1,0,1,3,2,2,1,3]),
    ([(6,10)],.pack,[2,1,0,2,0,2,0,1,2,0,2,1,2,0,1,0,2,1,1,1]),
    ([(6,10),(8,12)],.pack,[1,0,1,0,2,2,0,1,0,2,0,1,0,1,0,2,2,2,1,1,2]),
    ([(6,12)],.pack,[2,0,1,2,1,2,0,1,2,1,2,0,2,1,0,1,2,0,0,1]),
    ([(6,12),(8,10)],.pack,[2,0,1,0,1,2,0,1,0,1,0,2,0,1,0,1,2,2,2,1,2]),
    ([(8,10)],.pack,[2,1,0,1,0,2,1,0,1,0,1,2,1,0,1,0,2,2,2,2]),
    ([(8,12)],.pack,[0,1,0,1,2,2,1,0,1,2,1,0,1,0,1,2,2,2,0,2]),
    ([(10,12)],.pack,[2,1,0,1,0,2,1,2,1,0,1,2,1,0,1,0,3,2,2,3])])]
def book5_9 : Book := part5_9_0 ++ part5_9_1 ++ part5_9_2 ++ part5_9_3 ++ part5_9_4 ++ part5_9_5 ++ part5_9_6 ++ part5_9_7 ++ part5_9_8 ++ part5_9_9

def part7_7_0 : Book := [
  ([1,0,3,6,0,2,5],[([],.pack,[1,2,1,3,1,2,0,1,2,1,2,0,1,2,3,0,2,0,1]),
    ([(1,4)],.pack,[1,0,1,0,1,0,2,1,0,1,2,0,1,2,0,2,2,2,1,2]),
    ([(1,4),(10,13)],.pack,[1,2,0,1,2,1,2,1,2,0,2,1,0,2,0,1,2,0,0,0,1]),
    ([(10,13)],.pack,[1,2,0,1,2,1,2,1,2,0,2,1,0,2,0,1,2,0,0,1])]),
  ([1,0,3,6,2,0,5],[([],.pack,[2,1,0,2,1,3,1,2,1,2,1,0,2,1,0,3,1,0,2]),
    ([(1,5)],.pack,[0,1,2,0,1,0,1,0,1,2,1,0,2,1,2,0,1,2,2,2]),
    ([(1,5),(10,13)],.pack,[2,1,2,1,2,1,0,2,1,2,0,1,2,0,1,0,0,0,2,0,1]),
    ([(10,13)],.pack,[2,1,2,1,2,1,0,2,1,2,0,1,2,0,1,0,0,0,2,1])])]
def part7_7_1 : Book := [
  ([1,0,3,6,2,7,5],[([],.ordinary,[2,1,0,1,0,2,1,1,0,1,2,1,0,2,0,2,2,2,1,0])]),
  ([1,0,3,6,4,2,5],[([],.ordinary,[1,2,1,2,0,1,0,0,1,2,0,1,2,1,2,0,0,1,2,2])]),
  ([1,0,4,6,2,0,5],[([],.pack,[1,2,1,2,1,2,0,1,2,1,0,2,1,3,2,3,0,0,1]),
    ([(1,5)],.pack,[0,2,1,2,0,2,1,0,2,1,2,1,2,1,2,0,0,1,0,1]),
    ([(1,5),(9,13)],.pack,[0,2,1,2,0,2,1,0,2,1,2,1,2,1,2,0,0,1,0,1,0]),
    ([(9,13)],.pack,[1,2,1,0,1,2,0,1,0,1,2,0,1,0,2,0,2,2,1,2])]),
  ([1,0,4,6,2,7,5],[([],.ordinary,[2,1,0,1,2,0,1,1,2,1,0,1,0,2,0,2,2,0,1,2])])]
def part7_7_2 : Book := [
  ([1,0,4,7,0,2,5],[([],.pack,[1,3,1,2,1,0,2,1,2,1,0,2,1,2,0,2,0,3,1]),
    ([(1,4)],.pack,[1,0,1,0,1,2,0,1,2,1,0,2,1,0,2,2,2,0,1,2]),
    ([(1,4),(9,12)],.pack,[2,1,0,2,1,2,1,1,2,0,1,2,0,2,0,2,1,0,0,0,1]),
    ([(9,12)],.pack,[2,1,0,2,1,2,1,1,2,0,1,2,0,2,0,2,1,0,0,1])]),
  ([1,0,4,7,0,3,5],[([],.pack,[1,2,0,1,2,1,2,2,1,0,2,1,3,1,0,1,2,3,0]),
    ([(1,4)],.pack,[0,2,1,0,2,1,2,2,1,2,1,2,1,0,1,0,2,0,0,1]),
    ([(1,4),(8,12)],.pack,[0,2,1,0,2,1,2,2,1,2,1,2,1,0,1,0,2,0,0,1,0]),
    ([(8,12)],.pack,[1,2,0,1,2,1,0,0,1,2,0,1,0,1,2,1,2,0,2,2])])]
def part7_7_3 : Book := [
  ([1,0,4,7,0,3,6],[([],.pack,[2,1,0,2,1,2,1,1,2,1,3,1,2,0,3,2,1,0,0]),
    ([(1,4)],.pack,[2,0,1,2,0,2,1,1,2,0,1,2,1,2,0,2,0,1,0,1]),
    ([(1,4),(8,11)],.pack,[2,0,1,2,0,2,1,1,2,0,1,2,1,2,0,2,0,1,0,1,0]),
    ([(8,11)],.pack,[2,1,0,2,1,0,1,1,0,1,0,1,0,2,0,2,1,2,2,2])]),
  ([1,0,4,7,2,0,5],[([],.pack,[2,1,2,1,2,1,0,0,1,2,1,3,1,2,1,0,0,3,2]),
    ([(1,5)],.pack,[2,0,2,1,2,0,1,2,1,2,0,1,2,1,0,1,0,0,2,1]),
    ([(1,5),(9,12)],.pack,[2,0,2,1,2,0,1,2,1,2,0,1,2,1,0,1,0,0,2,1,0]),
    ([(9,12)],.pack,[2,1,0,1,2,1,0,2,1,0,1,0,1,0,1,2,2,0,2,2])])]
def part7_7_4 : Book := [
  ([1,0,4,7,3,0,5],[([],.pack,[3,1,2,0,1,2,1,1,2,1,2,1,2,0,2,0,1,3,0]),
    ([(1,5)],.pack,[0,1,0,2,1,0,1,1,2,1,0,1,2,0,2,2,1,0,2,2]),
    ([(1,5),(8,12)],.pack,[1,2,1,2,1,2,0,0,2,1,2,0,2,1,2,0,0,0,1,0,1]),
    ([(8,12)],.pack,[1,2,1,2,1,2,0,0,2,1,2,0,2,1,2,0,0,0,1,1])]),
  ([1,0,4,7,5,3,6],[([],.ordinary,[1,2,1,0,2,1,0,1,2,1,2,0,1,0,2,0,2,1,0,2])])]
def part7_7_5 : Book := [
  ([1,0,5,2,0,6,3],[([],.pack,[2,1,0,2,1,2,1,0,2,1,3,1,2,1,3,2,1,0,0]),
    ([(1,4)],.pack,[2,0,1,2,0,2,1,2,1,2,1,0,2,1,0,2,0,1,0,1]),
    ([(1,4),(10,13)],.pack,[2,0,1,2,0,2,1,2,1,2,1,0,2,1,0,2,0,1,0,1,0]),
    ([(10,13)],.pack,[2,1,0,2,1,0,1,2,0,1,0,1,0,1,0,2,1,2,2,2])]),
  ([1,0,5,2,0,6,4],[([],.pack,[1,2,0,1,2,1,2,1,3,1,2,0,1,2,0,1,2,3,0]),
    ([(1,4)],.pack,[0,2,1,0,2,1,2,0,1,2,1,2,1,2,1,0,2,0,0,1]),
    ([(1,4),(9,13)],.pack,[0,2,1,0,2,1,2,0,1,2,1,2,1,2,1,0,2,0,0,1,0]),
    ([(9,13)],.pack,[1,2,0,1,2,1,0,1,0,1,0,2,1,0,2,1,2,0,2,2])])]
def part7_7_6 : Book := [
  ([1,0,5,2,0,7,4],[([],.pack,[1,3,1,2,1,0,2,2,1,2,0,1,2,1,0,2,0,3,1]),
    ([(1,4)],.pack,[1,0,1,0,1,2,0,0,1,2,0,1,2,1,2,2,2,0,1,2]),
    ([(1,4),(9,12)],.pack,[2,1,0,2,1,2,1,2,0,2,1,0,2,1,0,2,1,0,0,0,1]),
    ([(9,12)],.pack,[2,1,0,2,1,2,1,2,0,2,1,0,2,1,0,2,1,0,0,1])]),
  ([1,0,5,2,4,6,3],[([],.ordinary,[1,2,1,0,2,1,0,0,1,0,2,1,2,1,2,0,2,1,0,2])])]
def part7_7_7 : Book := [
  ([1,0,5,2,6,0,4],[([],.pack,[3,1,2,0,1,2,1,0,2,1,2,1,2,1,2,0,1,3,0]),
    ([(1,5)],.pack,[0,1,0,2,1,0,1,0,2,1,0,1,2,1,2,2,1,0,2,2]),
    ([(1,5),(9,13)],.pack,[1,2,1,2,1,2,0,1,2,0,2,1,2,0,2,0,0,0,1,0,1]),
    ([(9,13)],.pack,[1,2,1,2,1,2,0,1,2,0,2,1,2,0,2,0,0,0,1,1])]),
  ([1,0,5,2,7,0,4],[([],.pack,[2,1,2,1,2,1,0,2,1,3,1,2,1,0,1,0,0,3,2]),
    ([(1,5)],.pack,[2,0,2,1,2,0,1,1,2,1,0,2,1,2,0,1,0,0,2,1]),
    ([(1,5),(9,12)],.pack,[2,0,2,1,2,0,1,1,2,1,0,2,1,2,0,1,0,0,2,1,0]),
    ([(9,12)],.pack,[2,1,0,1,2,1,0,0,1,0,1,0,1,2,1,2,2,0,2,2])])]
def part7_7_8 : Book := [
  ([1,0,5,3,7,0,4],[([],.pack,[1,2,1,2,1,2,0,3,1,2,0,1,2,1,2,3,0,0,1]),
    ([(1,5)],.pack,[0,2,1,2,0,2,1,1,2,1,2,1,2,0,2,0,0,1,0,1]),
    ([(1,5),(8,12)],.pack,[0,2,1,2,0,2,1,1,2,1,2,1,2,0,2,0,0,1,0,1,0]),
    ([(8,12)],.pack,[1,2,1,0,1,2,0,0,1,0,2,1,0,1,2,0,2,2,1,2])]),
  ([1,0,5,3,7,2,4],[([],.ordinary,[2,1,0,1,2,0,1,2,0,1,0,1,2,1,0,2,2,0,1,2])])]
def part7_7_9 : Book := [
  ([1,0,6,3,0,7,4],[([],.pack,[1,2,1,3,1,2,0,2,1,0,2,1,2,1,3,0,2,0,1]),
    ([(1,4)],.pack,[1,0,1,0,1,0,2,2,1,0,2,1,0,1,0,2,2,2,1,2]),
    ([(1,4),(8,11)],.pack,[1,2,0,1,2,1,2,2,0,1,2,0,2,1,0,1,2,0,0,0,1]),
    ([(8,11)],.pack,[1,2,0,1,2,1,2,2,0,1,2,0,2,1,0,1,2,0,0,1])]),
  ([1,0,6,3,5,7,4],[([],.ordinary,[1,2,1,2,0,1,0,1,2,1,0,2,1,0,2,0,0,1,2,2])])]
def part7_7_10 : Book := [
  ([1,0,6,3,7,0,4],[([],.pack,[2,1,0,2,1,3,1,1,2,0,1,2,1,2,0,3,1,0,2]),
    ([(1,5)],.pack,[0,1,2,0,1,0,1,1,2,0,1,2,1,0,2,0,1,2,2,2]),
    ([(1,5),(8,11)],.pack,[2,1,2,1,2,1,0,0,2,1,0,2,1,2,1,0,0,0,2,0,1]),
    ([(8,11)],.pack,[2,1,2,1,2,1,0,0,2,1,0,2,1,2,1,0,0,0,2,1])]),
  ([1,0,6,3,7,2,4],[([],.ordinary,[2,1,0,1,0,2,1,2,0,1,2,1,0,1,0,2,2,2,1,0])])]
def part7_7_11 : Book := [
  ([1,3,0,6,2,0,5],[([],.pack,[1,2,1,0,2,1,2,2,0,1,2,1,3,1,0,3,2,1,0]),
    ([(2,5)],.pack,[1,2,0,1,2,0,2,1,2,1,2,0,1,2,0,0,2,0,1,1]),
    ([(2,5),(10,13)],.pack,[1,2,0,1,2,0,2,1,2,1,2,0,1,2,0,0,2,0,1,1,0]),
    ([(10,13)],.pack,[1,2,1,0,2,1,0,0,2,1,0,1,0,1,2,0,2,1,2,2])]),
  ([1,3,0,6,2,7,5],[([],.ordinary,[0,1,2,1,0,2,1,1,0,1,2,1,2,0,2,2,0,2,1,0])]),
  ([1,3,5,2,0,6,4],[([],.ordinary,[2,0,1,2,1,0,1,1,2,0,1,0,1,2,0,1,2,0,2,2])]),
  ([1,3,5,2,0,7,4],[([],.ordinary,[0,2,1,2,1,0,1,1,2,0,1,2,1,0,2,1,0,0,2,2])]),
  ([1,3,5,2,6,0,4],[([],.ordinary,[2,0,1,0,1,2,1,1,0,2,1,0,1,2,0,1,2,2,2,0])])]
def part7_7_12 : Book := [
  ([1,3,5,2,7,0,4],[([],.ordinary,[0,2,1,0,1,2,1,1,0,2,1,2,1,0,2,1,0,2,2,0])]),
  ([1,3,5,2,7,4,6],[([],.ordinary,[0,1,0,2,0,1,2,2,0,1,0,1,2,0,1,2,2,1,1,2,0])]),
  ([1,3,5,7,2,4,6],[([],.ordinary,[0,1,0,2,0,1,2,2,0,1,0,1,2,0,1,2,2,1,1,2,0])]),
  ([1,3,5,7,2,6,4],[([],.ordinary,[1,2,0,1,0,2,0,0,1,2,0,2,0,1,2,0,1,2,2,1,1])]),
  ([1,3,5,7,4,2,6],[([],.ordinary,[2,0,1,0,2,0,1,2,0,2,0,1,0,1,0,1,2,2,1,1,2])])]
def part7_7_13 : Book := [
  ([1,3,6,0,2,5,0],[([],.pack,[1,2,1,2,0,1,2,0,2,1,3,1,2,1,3,0,0,1,2]),
    ([(3,6)],.pack,[1,2,0,2,1,0,2,2,1,2,1,0,2,1,0,0,1,0,2,1]),
    ([(3,6),(10,13)],.pack,[1,2,0,2,1,0,2,2,1,2,1,0,2,1,0,0,1,0,2,1,0]),
    ([(10,13)],.pack,[1,0,1,2,0,1,2,2,0,1,0,1,0,1,0,2,2,1,2,2])]),
  ([1,3,6,2,5,7,4],[([],.ordinary,[2,1,0,1,0,2,0,0,1,2,0,1,0,2,1,0,2,2,2,1,1])]),
  ([1,3,6,4,2,5,0],[([],.ordinary,[0,1,2,0,1,2,1,0,1,0,2,1,2,1,2,2,0,1,2,0])]),
  ([1,3,6,4,2,7,5],[([],.ordinary,[2,0,1,0,2,1,0,0,2,0,1,0,1,2,1,1,2,2,1,0,2])]),
  ([1,3,7,0,4,2,6],[([],.ordinary,[0,1,2,1,0,1,2,0,1,0,1,2,1,2,1,2,0,2,2,0])])]
def part7_7_14 : Book := [
  ([1,3,7,0,5,2,6],[([],.ordinary,[2,1,2,1,0,1,0,0,1,2,1,0,1,2,1,0,0,2,2,2])]),
  ([1,3,7,4,0,2,6],[([],.ordinary,[0,1,0,1,2,1,2,2,1,0,1,2,1,0,1,2,2,2,0,0])]),
  ([1,3,7,4,6,2,5],[([],.ordinary,[2,0,2,0,1,0,1,1,0,2,0,1,0,2,0,1,1,1,2,2,2])]),
  ([1,3,7,5,0,2,6],[([],.ordinary,[2,1,0,1,2,1,0,2,1,2,1,0,1,0,1,0,2,2,0,2])]),
  ([1,3,7,5,2,4,6],[([],.ordinary,[1,0,2,0,1,0,2,1,0,1,0,2,0,2,0,2,1,1,2,2,1])])]
def part7_7_15 : Book := [
  ([1,4,0,6,2,0,5],[([],.pack,[0,1,2,1,3,1,2,0,1,2,1,2,1,2,1,3,0,2,0]),
    ([(2,5)],.pack,[2,1,0,1,0,1,0,0,1,2,1,0,1,2,1,0,2,2,2,2]),
    ([(2,5),(9,13)],.pack,[2,1,2,0,1,2,1,1,0,2,1,2,0,2,0,0,1,2,0,0,1]),
    ([(9,13)],.pack,[2,1,2,0,1,2,1,1,0,2,1,2,0,2,0,0,1,2,0,1])]),
  ([1,4,0,6,2,5,0],[([],.pack,[1,2,1,0,2,1,3,0,2,1,2,1,2,1,2,0,3,1,0]),
    ([(2,6)],.pack,[1,0,1,2,0,1,0,0,2,1,0,1,2,1,2,2,0,1,2,2]),
    ([(2,6),(9,13)],.pack,[0,2,1,2,1,2,1,1,2,0,2,1,2,0,2,1,0,0,0,0,1]),
    ([(9,13)],.pack,[0,2,1,2,1,2,1,1,2,0,2,1,2,0,2,1,0,0,0,1])])]
def part7_7_16 : Book := [
  ([1,4,0,6,2,5,3],[([],.ordinary,[1,2,1,0,1,0,2,1,0,2,1,0,1,2,0,0,2,2,2,1])]),
  ([1,4,0,6,2,7,5],[([],.ordinary,[0,1,2,1,2,0,1,1,2,1,0,1,2,0,2,2,0,0,1,2])]),
  ([1,4,0,7,2,5,0],[([],.pack,[0,1,2,1,2,1,2,2,1,3,1,2,1,0,1,2,3,0,0]),
    ([(2,6)],.pack,[1,0,2,1,2,0,2,1,2,1,0,2,1,2,0,2,0,0,1,1]),
    ([(2,6),(9,12)],.pack,[1,0,2,1,2,0,2,1,2,1,0,2,1,2,0,2,0,0,1,1,0]),
    ([(9,12)],.pack,[0,1,2,1,0,1,2,0,1,0,1,0,1,2,1,2,0,2,2,2])]),
  ([1,4,0,7,2,5,3],[([],.ordinary,[1,2,1,0,1,2,0,1,0,2,1,2,1,0,2,0,2,2,0,1])])]
def part7_7_17 : Book := [
  ([1,4,0,7,3,0,5],[([],.pack,[2,1,3,1,2,1,0,2,1,2,1,2,1,0,1,0,2,0,3]),
    ([(2,5)],.pack,[0,1,0,1,0,1,2,2,1,0,1,2,1,0,1,2,2,2,0,2]),
    ([(2,5),(8,12)],.pack,[1,2,1,0,2,1,2,2,0,2,1,2,0,1,0,0,2,1,0,0,1]),
    ([(8,12)],.pack,[1,2,1,0,2,1,2,2,0,2,1,2,0,1,0,0,2,1,0,1])]),
  ([1,4,0,7,3,0,6],[([],.pack,[2,1,2,0,1,2,1,1,3,1,2,1,0,2,0,0,1,2,3]),
    ([(2,5)],.pack,[2,0,2,1,0,2,1,2,1,0,2,1,2,1,0,1,0,2,0,1]),
    ([(2,5),(8,11)],.pack,[2,0,2,1,0,2,1,2,1,0,2,1,2,1,0,1,0,2,0,1,0]),
    ([(8,11)],.pack,[0,1,2,0,1,2,1,1,0,1,0,1,2,0,2,2,1,2,0,2])])]
def part7_7_18 : Book := [
  ([1,4,0,7,3,5,0],[([],.pack,[0,2,1,2,1,2,1,3,1,2,0,1,2,1,2,1,0,0,3]),
    ([(2,6)],.pack,[1,2,0,2,1,2,0,1,2,1,2,1,2,0,2,0,1,0,0,1]),
    ([(2,6),(8,12)],.pack,[1,2,0,2,1,2,0,1,2,1,2,1,2,0,2,0,1,0,0,1,0]),
    ([(8,12)],.pack,[0,2,1,0,1,2,1,0,1,0,2,1,0,1,2,1,2,2,0,2])]),
  ([1,4,0,7,3,6,0],[([],.pack,[1,3,1,2,0,1,2,1,2,0,1,2,1,2,0,2,0,1,3]),
    ([(2,6)],.pack,[1,0,1,0,2,1,0,1,2,0,1,2,1,0,2,2,2,1,0,2]),
    ([(2,6),(8,11)],.pack,[0,1,2,1,2,1,2,0,2,1,0,2,1,2,1,2,0,0,0,0,1]),
    ([(8,11)],.pack,[0,1,2,1,2,1,2,0,2,1,0,2,1,2,1,2,0,0,0,1])])]
def part7_7_19 : Book := [
  ([1,4,2,6,3,7,5],[([],.ordinary,[2,0,1,0,1,2,0,0,1,0,2,0,1,2,1,1,2,2,2,0,1])]),
  ([1,4,2,7,3,0,5],[([],.ordinary,[1,0,2,1,2,1,0,0,2,1,0,1,2,1,2,2,1,0,0,2])]),
  ([1,4,2,7,3,0,6],[([],.ordinary,[1,2,0,1,2,1,0,0,2,1,2,1,0,1,2,0,1,2,0,2])]),
  ([1,4,2,7,3,5,0],[([],.ordinary,[1,0,2,1,0,1,2,2,0,1,0,1,2,1,0,2,1,0,2,2])]),
  ([1,4,2,7,3,6,0],[([],.ordinary,[1,2,0,1,0,1,2,2,0,1,2,1,0,1,0,0,1,2,2,2])]),
  ([1,4,2,7,5,3,6],[([],.ordinary,[0,1,2,0,1,0,2,2,1,0,1,0,2,0,1,2,0,1,2,2,1])])]
def part7_7_20 : Book := [
  ([1,4,6,0,2,5,0],[([],.pack,[2,1,2,1,0,2,1,1,3,1,2,0,1,2,0,0,3,2,1]),
    ([(3,6)],.pack,[2,1,2,0,1,2,0,0,1,2,1,2,1,2,1,0,0,2,0,1]),
    ([(3,6),(9,13)],.pack,[2,1,2,0,1,2,0,0,1,2,1,2,1,2,1,0,0,2,0,1,0]),
    ([(9,13)],.pack,[0,1,2,1,0,2,1,1,0,1,0,2,1,0,2,2,0,2,1,2])]),
  ([1,4,6,0,2,5,3],[([],.ordinary,[1,0,1,2,1,0,2,1,2,0,1,0,1,2,0,2,2,0,2,1])]),
  ([1,4,6,2,7,5,3],[([],.ordinary,[0,2,0,1,0,2,1,0,1,2,0,2,0,1,2,1,1,2,2,1,0])]),
  ([1,4,6,3,7,2,5],[([],.ordinary,[1,0,2,0,2,1,0,1,2,0,1,0,2,0,2,2,1,1,1,0,2])])]
def part7_7_21 : Book := [
  ([1,4,7,0,2,5,0],[([],.pack,[2,0,1,2,1,3,1,2,1,2,0,1,2,1,0,1,3,0,2]),
    ([(3,6)],.pack,[0,2,1,0,1,0,1,0,1,2,0,1,2,1,2,1,0,2,2,2]),
    ([(3,6),(9,12)],.pack,[1,2,1,2,0,1,2,2,0,2,1,0,2,1,0,0,0,1,2,0,1]),
    ([(9,12)],.pack,[1,2,1,2,0,1,2,2,0,2,1,0,2,1,0,0,0,1,2,1])]),
  ([1,4,7,0,2,5,3],[([],.ordinary,[1,0,1,2,1,2,0,1,2,0,1,2,1,0,2,2,2,0,0,1])])]
def part7_7_22 : Book := [
  ([1,4,7,0,3,6,0],[([],.pack,[0,2,1,3,1,2,1,2,1,0,2,1,2,1,3,1,0,2,0]),
    ([(3,6)],.pack,[2,0,1,0,1,0,1,2,1,0,2,1,0,1,0,1,2,2,2,2]),
    ([(3,6),(8,11)],.pack,[2,1,2,1,0,2,1,2,0,1,2,0,2,1,0,0,0,2,1,0,1]),
    ([(8,11)],.pack,[2,1,2,1,0,2,1,2,0,1,2,0,2,1,0,0,0,2,1,1])]),
  ([1,4,7,2,6,3,5],[([],.ordinary,[0,1,2,0,2,0,1,0,2,0,1,0,2,1,2,2,0,1,1,1,2])]),
  ([1,4,7,3,5,2,6],[([],.ordinary,[1,0,1,0,2,0,2,2,0,1,0,2,0,1,0,2,2,2,1,1,1])]),
  ([1,4,7,3,6,2,5],[([],.ordinary,[0,2,1,0,1,0,2,0,1,0,2,0,1,2,1,1,0,2,2,2,1])]),
  ([1,4,7,5,2,6,3],[([],.ordinary,[0,2,0,1,0,1,2,0,1,2,0,1,0,2,1,1,1,2,2,2,0])])]
def part7_7_23 : Book := [
  ([1,4,7,5,3,6,0],[([],.ordinary,[0,1,0,2,1,2,1,1,2,1,0,2,1,0,2,2,2,1,0,0])]),
  ([1,5,0,2,6,0,3],[([],.pack,[2,1,2,0,1,2,1,2,0,1,2,1,3,1,0,0,1,2,3]),
    ([(2,5)],.pack,[2,0,2,1,0,2,1,1,2,1,2,0,1,2,0,1,0,2,0,1]),
    ([(2,5),(10,13)],.pack,[2,0,2,1,0,2,1,1,2,1,2,0,1,2,0,1,0,2,0,1,0]),
    ([(10,13)],.pack,[0,1,2,0,1,2,1,0,2,1,0,1,0,1,2,2,1,2,0,2])])]
def part7_7_24 : Book := [
  ([1,5,0,2,6,0,4],[([],.pack,[2,1,3,1,2,1,0,0,1,2,1,2,1,2,1,0,2,0,3]),
    ([(2,5)],.pack,[0,1,0,1,0,1,2,0,1,2,1,0,1,2,1,2,2,2,0,2]),
    ([(2,5),(9,13)],.pack,[1,2,1,0,2,1,2,1,0,2,1,2,0,2,0,0,2,1,0,0,1]),
    ([(9,13)],.pack,[1,2,1,0,2,1,2,1,0,2,1,2,0,2,0,0,2,1,0,1])]),
  ([1,5,0,2,6,3,0],[([],.pack,[1,3,1,2,0,1,2,2,1,2,1,0,2,1,0,2,0,1,3]),
    ([(2,6)],.pack,[1,0,1,0,2,1,0,0,1,2,1,0,2,1,2,2,2,1,0,2]),
    ([(2,6),(10,13)],.pack,[0,1,2,1,2,1,2,2,1,2,0,1,2,0,1,2,0,0,0,0,1]),
    ([(10,13)],.pack,[0,1,2,1,2,1,2,2,1,2,0,1,2,0,1,2,0,0,0,1])])]
def part7_7_25 : Book := [
  ([1,5,0,2,6,4,0],[([],.pack,[0,2,1,2,1,2,1,1,2,1,0,2,1,3,2,1,0,0,3]),
    ([(2,6)],.pack,[1,2,0,2,1,2,0,0,2,1,2,1,2,1,2,0,1,0,0,1]),
    ([(2,6),(9,13)],.pack,[1,2,0,2,1,2,0,0,2,1,2,1,2,1,2,0,1,0,0,1,0]),
    ([(9,13)],.pack,[0,2,1,0,1,2,1,1,0,1,2,0,1,0,2,1,2,2,0,2])]),
  ([1,5,0,2,7,4,0],[([],.pack,[0,1,2,1,2,1,2,0,1,2,1,3,1,2,1,2,3,0,0]),
    ([(2,6)],.pack,[1,0,2,1,2,0,2,2,1,2,0,1,2,1,0,2,0,0,1,1]),
    ([(2,6),(9,12)],.pack,[1,0,2,1,2,0,2,2,1,2,0,1,2,1,0,2,0,0,1,1,0]),
    ([(9,12)],.pack,[0,1,2,1,0,1,2,2,1,0,1,0,1,0,1,2,0,2,2,2])])]
def part7_7_26 : Book := [
  ([1,5,0,2,7,4,6],[([],.ordinary,[1,2,1,0,1,2,0,0,1,2,1,2,0,1,2,0,2,2,0,1])]),
  ([1,5,0,3,7,0,4],[([],.pack,[0,1,2,1,3,1,2,2,1,2,1,2,1,0,1,3,0,2,0]),
    ([(2,5)],.pack,[2,1,0,1,0,1,0,2,1,0,1,2,1,0,1,0,2,2,2,2]),
    ([(2,5),(8,12)],.pack,[2,1,2,0,1,2,1,2,0,2,1,2,0,1,0,0,1,2,0,0,1]),
    ([(8,12)],.pack,[2,1,2,0,1,2,1,2,0,2,1,2,0,1,0,0,1,2,0,1])]),
  ([1,5,0,3,7,2,4],[([],.ordinary,[0,1,2,1,2,0,1,0,2,1,0,1,2,1,2,2,0,0,1,2])])]
def part7_7_27 : Book := [
  ([1,5,0,3,7,4,0],[([],.pack,[1,2,1,0,2,1,3,1,2,1,2,1,2,0,2,0,3,1,0]),
    ([(2,6)],.pack,[1,0,1,2,0,1,0,1,2,1,0,1,2,0,2,2,0,1,2,2]),
    ([(2,6),(8,12)],.pack,[0,2,1,2,1,2,1,0,2,1,2,0,2,1,2,1,0,0,0,0,1]),
    ([(8,12)],.pack,[0,2,1,2,1,2,1,0,2,1,2,0,2,1,2,1,0,0,0,1])]),
  ([1,5,0,3,7,4,6],[([],.ordinary,[1,2,1,0,1,0,2,2,1,0,1,2,0,1,0,0,2,2,2,1])])]
def part7_7_28 : Book := [
  ([1,5,2,0,6,3,0],[([],.pack,[0,2,1,3,1,2,1,1,2,1,2,0,1,2,3,1,0,2,0]),
    ([(3,6)],.pack,[2,0,1,0,1,0,1,1,0,1,2,0,1,2,0,1,2,2,2,2]),
    ([(3,6),(10,13)],.pack,[2,1,2,1,0,2,1,1,2,0,2,1,0,2,0,0,0,2,1,0,1]),
    ([(10,13)],.pack,[2,1,2,1,0,2,1,1,2,0,2,1,0,2,0,0,0,2,1,1])]),
  ([1,5,2,0,7,4,0],[([],.pack,[2,0,1,2,1,3,1,1,2,1,0,2,1,2,0,1,3,0,2]),
    ([(3,6)],.pack,[0,2,1,0,1,0,1,1,2,1,0,2,1,0,2,1,0,2,2,2]),
    ([(3,6),(9,12)],.pack,[1,2,1,2,0,1,2,1,2,0,1,2,0,2,0,0,0,1,2,0,1]),
    ([(9,12)],.pack,[1,2,1,2,0,1,2,1,2,0,1,2,0,2,0,0,0,1,2,1])])]
def part7_7_29 : Book := [
  ([1,5,2,0,7,4,6],[([],.ordinary,[1,0,1,2,1,2,0,0,1,2,1,0,2,1,2,2,2,0,0,1])]),
  ([1,5,2,4,6,3,0],[([],.ordinary,[0,1,0,2,1,2,1,0,1,2,0,1,2,1,2,2,2,1,0,0])]),
  ([1,5,2,4,7,3,6],[([],.ordinary,[0,2,0,1,0,1,2,2,0,1,0,2,1,0,1,1,1,2,2,2,0])]),
  ([1,5,2,6,3,7,4],[([],.ordinary,[2,0,1,0,1,2,0,0,1,0,2,0,1,2,1,1,2,2,2,0,1])]),
  ([1,5,2,6,4,7,3],[([],.ordinary,[1,0,1,0,2,0,2,1,0,2,0,1,0,2,0,2,2,2,1,1,1])]),
  ([1,5,2,7,3,6,4],[([],.ordinary,[0,1,2,0,2,0,1,1,2,0,1,0,2,0,2,2,0,1,1,1,2])])]
def part7_7_30 : Book := [
  ([1,5,3,0,7,4,0],[([],.pack,[2,1,2,1,0,2,1,2,1,0,2,1,3,1,0,0,3,2,1]),
    ([(3,6)],.pack,[2,1,2,0,1,2,0,2,1,2,1,2,1,0,1,0,0,2,0,1]),
    ([(3,6),(8,12)],.pack,[2,1,2,0,1,2,0,2,1,2,1,2,1,0,1,0,0,2,0,1,0]),
    ([(8,12)],.pack,[0,1,2,1,0,2,1,0,1,2,0,1,0,1,2,2,0,2,1,2])]),
  ([1,5,3,0,7,4,6],[([],.ordinary,[1,0,1,2,1,0,2,2,1,0,1,0,2,1,0,2,2,0,2,1])]),
  ([1,5,3,6,2,7,4],[([],.ordinary,[1,0,2,0,2,1,0,0,2,0,1,0,2,1,2,2,1,1,1,0,2])]),
  ([1,5,3,7,2,4,6],[([],.ordinary,[0,2,0,1,0,2,1,1,0,2,0,2,1,0,2,1,1,2,2,1,0])]),
  ([1,5,7,2,4,6,3],[([],.ordinary,[0,1,2,0,1,0,2,0,2,0,1,0,1,2,1,2,0,1,2,2,1])])]
def part7_7_31 : Book := [
  ([1,5,7,2,6,0,3],[([],.ordinary,[1,2,0,1,2,1,0,1,0,1,2,1,2,0,2,0,1,2,0,2])]),
  ([1,5,7,2,6,0,4],[([],.ordinary,[1,0,2,1,2,1,0,1,2,1,0,1,2,0,2,2,1,0,0,2])]),
  ([1,5,7,2,6,3,0],[([],.ordinary,[1,2,0,1,0,1,2,1,0,1,2,1,0,2,0,0,1,2,2,2])]),
  ([1,5,7,2,6,4,0],[([],.ordinary,[1,0,2,1,0,1,2,1,2,1,0,1,0,2,0,2,1,0,2,2])]),
  ([1,5,7,3,6,2,4],[([],.ordinary,[0,2,1,0,1,0,2,0,1,0,2,0,1,2,1,1,0,2,2,2,1])])]
def part7_7_32 : Book := [
  ([1,6,0,3,7,0,4],[([],.pack,[1,2,1,0,2,1,2,1,3,1,2,1,0,2,0,3,2,1,0]),
    ([(2,5)],.pack,[1,2,0,1,2,0,2,2,1,0,2,1,2,1,0,0,2,0,1,1]),
    ([(2,5),(8,11)],.pack,[1,2,0,1,2,0,2,2,1,0,2,1,2,1,0,0,2,0,1,1,0]),
    ([(8,11)],.pack,[1,2,1,0,2,1,0,1,0,1,0,1,2,0,2,0,2,1,2,2])]),
  ([1,6,0,3,7,2,4],[([],.ordinary,[0,1,2,1,0,2,1,0,2,1,2,1,0,1,2,2,0,2,1,0])]),
  ([1,6,2,0,4,7,3],[([],.ordinary,[2,1,2,1,0,1,0,2,1,0,1,2,1,0,1,0,0,2,2,2])]),
  ([1,6,2,0,5,7,3],[([],.ordinary,[0,1,2,1,0,1,2,2,1,2,1,0,1,0,1,2,0,2,2,0])]),
  ([1,6,2,4,0,7,3],[([],.ordinary,[2,1,0,1,2,1,0,0,1,0,1,2,1,2,1,0,2,2,0,2])])]
def part7_7_33 : Book := [
  ([1,6,2,4,7,5,3],[([],.ordinary,[1,0,2,0,1,0,2,2,0,2,0,1,0,1,0,2,1,1,2,2,1])]),
  ([1,6,2,5,0,7,3],[([],.ordinary,[0,1,0,1,2,1,2,0,1,2,1,0,1,2,1,2,2,2,0,0])]),
  ([1,6,2,5,3,7,4],[([],.ordinary,[2,0,2,0,1,0,1,2,0,1,0,2,0,1,0,1,1,1,2,2,2])]),
  ([1,6,3,0,7,4,0],[([],.pack,[1,2,1,2,0,1,2,1,2,1,3,1,2,0,3,0,0,1,2]),
    ([(3,6)],.pack,[1,2,0,2,1,0,2,1,2,0,1,2,1,2,0,0,1,0,2,1]),
    ([(3,6),(8,11)],.pack,[1,2,0,2,1,0,2,1,2,0,1,2,1,2,0,0,1,0,2,1,0]),
    ([(8,11)],.pack,[1,0,1,2,0,1,2,1,0,1,0,1,0,2,0,2,2,1,2,2])]),
  ([1,6,3,5,7,2,4],[([],.ordinary,[2,0,1,0,2,1,0,2,1,0,1,0,2,0,1,1,2,2,1,0,2])])]
def part7_7_34 : Book := [
  ([1,6,3,5,7,4,0],[([],.ordinary,[0,1,2,0,1,2,1,1,2,1,2,0,1,0,2,2,0,1,2,0])]),
  ([1,6,3,7,4,2,5],[([],.ordinary,[2,1,0,1,0,2,0,2,0,1,0,2,1,0,1,0,2,2,2,1,1])]),
  ([1,6,4,2,5,7,3],[([],.ordinary,[2,0,1,0,2,0,1,1,0,1,0,2,0,2,0,1,2,2,1,1,2])]),
  ([1,6,4,2,7,3,5],[([],.ordinary,[1,2,0,1,0,2,0,1,0,2,0,2,1,0,2,0,1,2,2,1,1])]),
  ([1,6,4,2,7,5,3],[([],.ordinary,[0,1,0,2,0,1,2,0,2,1,0,1,0,2,1,2,2,1,1,2,0])]),
  ([1,6,4,7,0,2,5],[([],.ordinary,[0,2,1,2,1,0,1,0,1,2,1,0,2,1,2,1,0,0,2,2])]),
  ([1,6,4,7,0,3,5],[([],.ordinary,[2,0,1,2,1,0,1,2,1,0,1,0,2,1,0,1,2,0,2,2])]),
  ([1,6,4,7,2,0,5],[([],.ordinary,[0,2,1,0,1,2,1,0,1,2,1,2,0,1,2,1,0,2,2,0])])]
def part7_7_35 : Book := [
  ([1,6,4,7,2,5,3],[([],.ordinary,[0,1,0,2,0,1,2,0,2,1,0,1,0,2,1,2,2,1,1,2,0])]),
  ([1,6,4,7,3,0,5],[([],.ordinary,[2,0,1,0,1,2,1,2,1,0,1,2,0,1,0,1,2,2,2,0])])]
def book7_7 : Book := part7_7_0 ++ part7_7_1 ++ part7_7_2 ++ part7_7_3 ++ part7_7_4 ++ part7_7_5 ++ part7_7_6 ++ part7_7_7 ++ part7_7_8 ++ part7_7_9 ++ part7_7_10 ++ part7_7_11 ++ part7_7_12 ++ part7_7_13 ++ part7_7_14 ++ part7_7_15 ++ part7_7_16 ++ part7_7_17 ++ part7_7_18 ++ part7_7_19 ++ part7_7_20 ++ part7_7_21 ++ part7_7_22 ++ part7_7_23 ++ part7_7_24 ++ part7_7_25 ++ part7_7_26 ++ part7_7_27 ++ part7_7_28 ++ part7_7_29 ++ part7_7_30 ++ part7_7_31 ++ part7_7_32 ++ part7_7_33 ++ part7_7_34 ++ part7_7_35

def part7_9_0 : Book := [
  ([1,3,5,8,2,4,7],[([],.ordinary,[0,2,1,0,2,0,2,0,2,0,2,1,2,0,1,2,1,1,0,2,1,1,1]),
    ([(12,15)],.ordinary,[0,2,1,0,2,0,2,0,2,0,2,1,2,0,1,2,1,1,0,2,1,1,1,0])]),
  ([1,3,6,8,2,4,7],[([],.ordinary,[0,2,1,0,2,0,2,0,2,0,2,1,2,0,1,2,1,1,0,2,1,1,1]),
    ([(11,15)],.ordinary,[0,2,1,0,2,0,2,0,2,0,2,1,2,0,1,2,1,1,0,2,1,1,1,0])]),
  ([1,3,6,8,2,5,7],[([],.ordinary,[1,0,2,0,2,0,2,2,0,1,2,0,2,0,2,1,0,2,1,1,1,1,1]),
    ([(10,15)],.ordinary,[1,0,2,0,2,0,2,2,0,1,2,0,2,0,2,1,0,2,1,1,1,1,1,0])]),
  ([1,3,6,9,2,4,7],[([],.ordinary,[2,0,2,0,2,1,0,2,0,2,1,2,0,1,2,0,1,1,1,1,1,0,2]),
    ([(11,14)],.ordinary,[2,0,2,0,2,1,0,2,0,2,1,2,0,1,2,0,1,1,1,1,1,0,2,0])])]
def part7_9_1 : Book := [
  ([1,3,6,9,2,5,7],[([],.ordinary,[0,2,0,2,0,1,2,2,0,2,1,0,2,1,2,0,1,1,1,1,1,2,0]),
    ([(10,14)],.ordinary,[0,2,0,2,0,1,2,2,0,2,1,0,2,1,2,0,1,1,1,1,1,2,0,0])]),
  ([1,3,6,9,2,5,8],[([],.ordinary,[0,2,0,2,0,1,2,2,0,2,1,0,2,1,2,0,1,1,1,1,1,2,0]),
    ([(10,13)],.ordinary,[0,2,0,2,0,1,2,2,0,2,1,0,2,1,2,0,1,1,1,1,1,2,0,0])]),
  ([1,4,6,8,2,5,7],[([],.ordinary,[1,2,0,2,0,2,0,0,2,1,2,0,2,0,2,1,2,0,1,1,1,1,1]),
    ([(9,15)],.ordinary,[1,2,0,2,0,2,0,0,2,1,2,0,2,0,2,1,2,0,1,1,1,1,1,0])]),
  ([1,4,6,9,2,5,7],[([],.ordinary,[0,2,0,1,2,0,2,2,1,2,0,2,0,2,1,0,1,1,1,2,0,1,1]),
    ([(9,14)],.ordinary,[0,2,0,1,2,0,2,2,1,2,0,2,0,2,1,0,1,1,1,2,0,1,1,0])])]
def part7_9_2 : Book := [
  ([1,4,6,9,2,5,8],[([],.ordinary,[2,1,0,2,0,2,0,0,2,1,2,0,1,2,0,2,1,0,2,1,1,1,1]),
    ([(9,13)],.ordinary,[2,1,0,2,0,2,0,0,2,1,2,0,1,2,0,2,1,0,2,1,1,1,1,0])]),
  ([1,4,6,9,3,5,7],[([],.ordinary,[0,2,0,2,0,2,1,1,2,0,2,0,2,1,2,0,2,1,1,1,1,1,0]),
    ([(8,14)],.ordinary,[0,2,0,2,0,2,1,1,2,0,2,0,2,1,2,0,2,1,1,1,1,1,0,0])]),
  ([1,4,6,9,3,5,8],[([],.ordinary,[2,0,2,0,2,0,1,1,2,0,2,0,2,1,0,2,0,1,1,1,1,1,2]),
    ([(8,13)],.ordinary,[2,0,2,0,2,0,1,1,2,0,2,0,2,1,0,2,0,1,1,1,1,1,2,0])]),
  ([1,4,7,9,2,5,8],[([],.ordinary,[0,1,2,0,2,0,2,0,2,1,0,2,1,2,0,2,1,2,0,1,1,1,1]),
    ([(9,12)],.ordinary,[0,1,2,0,2,0,2,0,2,1,0,2,1,2,0,2,1,2,0,1,1,1,1,0])])]
def part7_9_3 : Book := [
  ([1,4,7,9,3,5,8],[([],.ordinary,[2,0,2,0,1,2,0,2,1,0,2,1,2,0,2,0,1,1,1,1,2,0,1]),
    ([(8,12)],.ordinary,[2,0,2,0,1,2,0,2,1,0,2,1,2,0,2,0,1,1,1,1,2,0,1,0])]),
  ([1,4,7,9,3,6,8],[([],.ordinary,[2,0,2,0,1,2,0,2,1,0,2,1,2,0,2,0,1,1,1,1,2,0,1]),
    ([(8,11)],.ordinary,[2,0,2,0,1,2,0,2,1,0,2,1,2,0,2,0,1,1,1,1,2,0,1,0])]),
  ([1,7,4,2,8,5,3],[([],.ordinary,[2,0,2,0,1,2,0,0,2,0,2,1,2,0,1,2,1,1,1,1,2,0,1]),
    ([(12,15)],.ordinary,[2,0,2,0,1,2,0,0,2,0,2,1,2,0,1,2,1,1,1,1,2,0,1,0])]),
  ([1,7,4,2,8,6,3],[([],.ordinary,[2,0,2,0,1,2,0,0,2,0,2,1,2,0,1,2,1,1,1,1,2,0,1]),
    ([(11,15)],.ordinary,[2,0,2,0,1,2,0,0,2,0,2,1,2,0,1,2,1,1,1,1,2,0,1,0])])]
def part7_9_4 : Book := [
  ([1,7,4,2,9,6,3],[([],.ordinary,[0,1,2,0,2,0,2,2,0,2,1,2,0,1,2,0,1,2,0,1,1,1,1]),
    ([(11,14)],.ordinary,[0,1,2,0,2,0,2,2,0,2,1,2,0,1,2,0,1,2,0,1,1,1,1,0])]),
  ([1,7,5,2,8,6,3],[([],.ordinary,[2,0,2,0,2,0,1,2,0,1,2,0,2,0,2,1,0,1,1,1,1,1,2]),
    ([(10,15)],.ordinary,[2,0,2,0,2,0,1,2,0,1,2,0,2,0,2,1,0,1,1,1,1,1,2,0])]),
  ([1,7,5,2,8,6,4],[([],.ordinary,[0,2,0,2,0,2,1,0,2,1,2,0,2,0,2,1,2,1,1,1,1,1,0]),
    ([(9,15)],.ordinary,[0,2,0,2,0,2,1,0,2,1,2,0,2,0,2,1,2,1,1,1,1,1,0,0])]),
  ([1,7,5,2,9,6,3],[([],.ordinary,[2,1,0,2,0,2,0,2,0,2,1,0,2,1,2,0,1,0,2,1,1,1,1]),
    ([(10,14)],.ordinary,[2,1,0,2,0,2,0,2,0,2,1,0,2,1,2,0,1,0,2,1,1,1,1,0])])]
def part7_9_5 : Book := [
  ([1,7,5,2,9,6,4],[([],.ordinary,[0,2,0,1,2,0,2,0,1,2,0,2,0,2,1,2,1,1,1,2,0,1,1]),
    ([(9,14)],.ordinary,[0,2,0,1,2,0,2,0,1,2,0,2,0,2,1,2,1,1,1,2,0,1,1,0])]),
  ([1,7,5,3,9,6,4],[([],.ordinary,[1,2,0,2,0,2,0,1,2,0,2,0,2,1,2,0,2,0,1,1,1,1,1]),
    ([(8,14)],.ordinary,[1,2,0,2,0,2,0,1,2,0,2,0,2,1,2,0,2,0,1,1,1,1,1,0])]),
  ([1,8,5,2,9,6,3],[([],.ordinary,[0,2,0,2,0,1,2,0,2,1,2,0,1,2,0,2,1,1,1,1,1,2,0]),
    ([(10,13)],.ordinary,[0,2,0,2,0,1,2,0,2,1,2,0,1,2,0,2,1,1,1,1,1,2,0,0])]),
  ([1,8,5,2,9,6,4],[([],.ordinary,[0,2,0,2,0,1,2,0,2,1,2,0,1,2,0,2,1,1,1,1,1,2,0]),
    ([(9,13)],.ordinary,[0,2,0,2,0,1,2,0,2,1,2,0,1,2,0,2,1,1,1,1,1,2,0,0])])]
def part7_9_6 : Book := [
  ([1,8,5,2,9,7,4],[([],.ordinary,[2,0,2,0,2,1,0,0,2,1,0,2,1,2,0,2,1,1,1,1,1,0,2]),
    ([(9,12)],.ordinary,[2,0,2,0,2,1,0,0,2,1,0,2,1,2,0,2,1,1,1,1,1,0,2,0])]),
  ([1,8,5,3,9,6,4],[([],.ordinary,[1,0,2,0,2,0,2,1,2,0,2,0,2,1,0,2,0,2,1,1,1,1,1]),
    ([(8,13)],.ordinary,[1,0,2,0,2,0,2,1,2,0,2,0,2,1,0,2,0,2,1,1,1,1,1,0])]),
  ([1,8,5,3,9,7,4],[([],.ordinary,[0,2,1,0,2,0,2,2,1,0,2,1,2,0,2,0,1,1,0,2,1,1,1]),
    ([(8,12)],.ordinary,[0,2,1,0,2,0,2,2,1,0,2,1,2,0,2,0,1,1,0,2,1,1,1,0])]),
  ([1,8,6,3,9,7,4],[([],.ordinary,[0,2,1,0,2,0,2,2,1,0,2,1,2,0,2,0,1,1,0,2,1,1,1]),
    ([(8,11)],.ordinary,[0,2,1,0,2,0,2,2,1,0,2,1,2,0,2,0,1,1,0,2,1,1,1,0])])]
def book7_9 : Book := part7_9_0 ++ part7_9_1 ++ part7_9_2 ++ part7_9_3 ++ part7_9_4 ++ part7_9_5 ++ part7_9_6

def part9_9_0 : Book := [
  ([1,3,5,8,2,6,9,4,7],[([],.ordinary,[2,0,1,0,1,0,2,0,1,1,0,2,0,1,0,1,0,2,0,1,2,2,2,2,1,1,2])]),
  ([1,3,6,8,2,5,9,4,7],[([],.ordinary,[2,0,1,0,1,0,2,0,1,1,0,2,0,1,0,1,0,2,0,1,2,2,2,2,1,1,2])]),
  ([1,3,6,9,4,7,2,5,8],[([],.ordinary,[2,1,0,2,0,1,0,1,0,0,1,2,0,1,0,1,0,2,1,0,2,1,1,2,2,2,2])]),
  ([1,3,6,9,4,8,2,5,7],[([],.ordinary,[2,1,0,2,0,1,0,1,0,0,1,2,0,1,0,1,0,2,1,0,2,1,1,2,2,2,2])]),
  ([1,3,6,9,5,2,8,4,7],[([],.ordinary,[0,2,0,1,2,0,1,0,1,0,2,0,1,2,0,1,0,1,2,1,1,2,0,1,2,2,2])]),
  ([1,3,7,9,4,6,2,8,5],[([],.ordinary,[2,1,0,2,0,1,0,1,0,0,1,2,0,1,0,1,0,2,1,0,2,1,1,2,2,2,2])]),
  ([1,3,7,9,5,2,8,4,6],[([],.ordinary,[0,2,0,1,0,1,0,2,1,1,0,2,0,1,2,0,1,0,2,1,1,2,2,2,2,1,0])]),
  ([1,3,8,5,2,7,9,4,6],[([],.ordinary,[2,0,1,0,1,0,2,0,1,1,0,2,0,1,0,1,0,2,0,1,2,2,2,2,1,1,2])])]
def part9_9_1 : Book := [
  ([1,4,6,8,2,5,9,3,7],[([],.ordinary,[1,0,2,1,0,2,0,1,0,1,0,1,0,2,0,1,2,0,2,2,1,0,2,1,1,2,2])]),
  ([1,4,6,9,2,5,8,3,7],[([],.ordinary,[0,1,0,2,1,0,2,0,1,1,2,0,1,0,1,0,2,0,2,2,2,1,0,2,1,1,2])]),
  ([1,4,6,9,3,7,2,5,8],[([],.ordinary,[0,1,0,1,0,2,0,1,2,2,0,1,0,1,0,2,1,0,1,2,2,2,2,1,1,2,0])]),
  ([1,4,6,9,3,8,5,2,7],[([],.ordinary,[2,0,1,0,1,0,2,1,0,2,1,0,2,0,1,0,1,0,1,1,2,2,2,2,1,0,2])]),
  ([1,4,7,2,5,8,3,9,6],[([],.ordinary,[2,0,1,0,1,0,2,0,1,1,0,2,0,1,0,1,0,2,0,1,2,2,2,2,1,1,2])]),
  ([1,4,7,2,5,9,3,6,8],[([],.ordinary,[1,0,2,0,1,0,1,0,2,2,0,1,0,1,0,2,0,1,0,2,1,1,2,2,2,2,1])]),
  ([1,4,7,2,6,9,3,5,8],[([],.ordinary,[1,0,2,0,1,0,1,0,2,2,0,1,0,1,0,2,0,1,0,2,1,1,2,2,2,2,1])]),
  ([1,4,7,2,6,9,3,8,5],[([],.ordinary,[0,2,0,1,0,1,0,2,1,0,1,0,2,1,0,2,0,1,2,1,1,2,2,2,2,1,0])])]
def part9_9_2 : Book := [
  ([1,4,7,2,8,5,3,9,6],[([],.ordinary,[2,0,1,0,1,0,2,0,1,1,0,2,0,1,0,1,0,2,0,1,2,2,2,2,1,1,2])]),
  ([1,4,7,2,8,5,9,3,6],[([],.ordinary,[0,2,1,0,2,0,1,0,1,0,1,0,2,0,1,2,0,1,2,1,0,2,1,1,2,2,2])]),
  ([1,4,7,2,9,5,3,8,6],[([],.ordinary,[0,1,0,2,1,0,2,0,1,0,2,0,1,0,1,0,2,1,2,2,2,1,0,2,1,1,2])]),
  ([1,4,7,3,9,5,8,2,6],[([],.ordinary,[0,1,0,2,1,0,2,0,1,0,2,0,1,0,1,0,2,1,2,2,2,1,0,2,1,1,2])]),
  ([1,4,7,3,9,6,2,5,8],[([],.ordinary,[1,0,1,0,2,1,0,2,0,1,0,1,0,2,1,0,2,0,2,2,2,2,1,0,2,1,1])]),
  ([1,4,7,3,9,6,2,8,5],[([],.ordinary,[0,2,0,1,0,1,0,2,1,0,1,0,2,1,0,2,0,1,2,1,1,2,2,2,2,1,0])]),
  ([1,4,7,9,2,5,8,3,6],[([],.ordinary,[0,1,0,2,1,0,2,0,1,1,2,0,1,0,1,0,2,0,2,2,2,1,0,2,1,1,2])]),
  ([1,4,7,9,3,5,8,2,6],[([],.ordinary,[1,0,1,0,2,1,0,2,0,0,2,0,1,2,0,1,0,1,2,2,2,2,1,0,2,1,1])])]
def part9_9_3 : Book := [
  ([1,4,7,9,3,6,2,8,5],[([],.ordinary,[0,2,0,1,0,1,0,2,1,0,1,0,2,1,0,2,0,1,2,1,1,2,2,2,2,1,0])]),
  ([1,4,8,2,5,7,9,3,6],[([],.ordinary,[0,2,0,1,2,0,1,0,1,0,1,0,2,1,0,2,0,1,2,1,1,2,0,1,2,2,2])]),
  ([1,4,8,2,5,9,6,3,7],[([],.ordinary,[0,1,0,2,1,0,2,0,1,0,2,0,1,2,0,1,0,1,2,2,2,1,0,2,1,1,2])]),
  ([1,4,8,2,6,9,3,5,7],[([],.ordinary,[0,1,0,2,0,1,2,0,1,0,2,1,0,2,0,1,0,1,2,2,2,1,1,2,0,1,2])]),
  ([1,4,8,3,6,9,2,5,7],[([],.ordinary,[1,0,2,0,1,2,0,1,0,0,2,0,1,0,1,0,2,1,2,2,1,1,2,0,1,2,2])]),
  ([1,4,8,3,6,9,5,2,7],[([],.ordinary,[2,0,1,0,1,0,2,1,0,2,1,0,2,0,1,0,1,0,1,1,2,2,2,2,1,0,2])]),
  ([1,4,8,5,2,6,9,3,7],[([],.ordinary,[1,0,2,0,1,2,0,1,0,1,0,1,0,2,1,0,2,0,2,2,1,1,2,0,1,2,2])]),
  ([1,4,8,5,2,7,3,9,6],[([],.ordinary,[2,0,1,0,1,0,2,0,1,1,0,2,0,1,0,1,0,2,0,1,2,2,2,2,1,1,2])])]
def part9_9_4 : Book := [
  ([1,4,8,5,2,9,6,3,7],[([],.ordinary,[0,1,0,1,0,2,0,1,2,0,1,0,1,0,2,1,0,2,1,2,2,2,2,1,1,2,0])]),
  ([1,4,8,6,2,9,5,3,7],[([],.ordinary,[0,1,0,2,0,1,2,0,1,0,2,0,1,2,0,1,0,1,2,2,2,1,1,2,0,1,2])]),
  ([1,4,9,6,2,5,8,3,7],[([],.ordinary,[0,1,2,0,1,0,1,0,2,0,1,0,1,0,2,0,1,2,1,2,0,1,2,2,2,2,1])]),
  ([1,4,9,6,3,8,2,5,7],[([],.ordinary,[0,1,2,0,1,0,1,0,2,0,1,0,1,0,2,0,1,2,1,2,0,1,2,2,2,2,1])]),
  ([1,4,9,6,3,8,5,2,7],[([],.ordinary,[2,0,1,0,1,0,2,1,0,2,1,0,2,0,1,0,1,0,1,1,2,2,2,2,1,0,2])]),
  ([1,5,2,8,3,6,9,4,7],[([],.ordinary,[1,0,2,0,1,0,1,0,2,2,0,1,0,1,0,2,0,1,0,2,1,1,2,2,2,2,1])]),
  ([1,5,2,8,4,9,6,3,7],[([],.ordinary,[1,0,2,0,1,0,1,0,2,2,0,1,0,1,0,2,0,1,0,2,1,1,2,2,2,2,1])]),
  ([1,5,2,8,6,3,9,4,7],[([],.ordinary,[1,0,2,0,1,0,1,0,2,2,0,1,0,1,0,2,0,1,0,2,1,1,2,2,2,2,1])])]
def part9_9_5 : Book := [
  ([1,5,3,8,6,2,9,4,7],[([],.ordinary,[1,0,2,0,1,2,0,1,0,1,2,0,1,0,1,0,2,0,2,2,1,1,2,0,1,2,2])]),
  ([1,5,7,2,4,9,6,3,8],[([],.ordinary,[1,0,2,0,1,0,1,0,2,2,0,1,0,1,0,2,0,1,0,2,1,1,2,2,2,2,1])]),
  ([1,5,7,3,9,6,2,4,8],[([],.ordinary,[1,2,0,1,0,1,0,2,0,0,1,0,2,1,0,2,0,1,2,0,1,2,2,2,2,1,1])]),
  ([1,5,8,2,4,6,9,3,7],[([],.ordinary,[1,0,1,0,2,1,0,2,0,1,0,2,0,1,2,0,1,0,2,2,2,2,1,0,2,1,1])]),
  ([1,5,8,2,4,7,9,3,6],[([],.ordinary,[0,1,0,1,0,2,1,0,2,0,1,0,1,0,2,0,1,2,1,2,2,2,2,1,0,2,1])]),
  ([1,5,8,2,6,3,9,4,7],[([],.ordinary,[1,0,1,0,2,0,1,2,0,1,0,2,1,0,2,0,1,0,2,2,2,2,1,1,2,0,1])]),
  ([1,5,8,2,6,3,9,7,4],[([],.ordinary,[1,2,0,1,0,1,0,2,0,0,1,0,2,1,0,2,0,1,2,0,1,2,2,2,2,1,1])]),
  ([1,5,8,2,6,4,9,7,3],[([],.ordinary,[0,1,0,1,0,2,0,1,2,0,1,2,0,1,0,1,0,2,1,2,2,2,2,1,1,2,0])])]
def part9_9_6 : Book := [
  ([1,5,8,2,6,9,3,7,4],[([],.ordinary,[1,2,0,1,0,1,0,2,0,0,1,0,2,1,0,2,0,1,2,0,1,2,2,2,2,1,1])]),
  ([1,5,8,2,7,4,9,3,6],[([],.ordinary,[0,2,0,1,2,0,1,0,1,0,1,0,2,0,1,2,0,1,2,1,1,2,0,1,2,2,2])]),
  ([1,5,8,3,6,9,2,4,7],[([],.ordinary,[1,0,2,0,1,2,0,1,0,0,2,0,1,0,1,0,2,1,2,2,1,1,2,0,1,2,2])]),
  ([1,5,8,3,9,6,2,7,4],[([],.ordinary,[1,2,0,1,0,1,0,2,0,0,1,0,2,1,0,2,0,1,2,0,1,2,2,2,2,1,1])]),
  ([1,5,9,3,6,2,8,4,7],[([],.ordinary,[1,0,2,0,1,2,0,1,0,1,2,0,1,0,1,0,2,0,2,2,1,1,2,0,1,2,2])]),
  ([1,5,9,3,6,8,2,4,7],[([],.ordinary,[0,2,0,1,2,0,1,0,1,1,0,1,0,2,1,0,2,0,2,1,1,2,0,1,2,2,2])]),
  ([1,6,2,8,5,3,9,7,4],[([],.ordinary,[0,2,0,1,2,0,1,0,1,0,2,0,1,2,0,1,0,1,2,1,1,2,0,1,2,2,2])]),
  ([1,6,2,8,5,9,3,7,4],[([],.ordinary,[1,0,2,0,1,2,0,1,0,0,2,0,1,0,1,0,2,1,2,2,1,1,2,0,1,2,2])])]
def part9_9_7 : Book := [
  ([1,6,3,8,2,5,9,4,7],[([],.ordinary,[1,2,0,1,0,1,0,2,0,1,0,2,0,1,2,0,1,0,2,0,1,2,2,2,2,1,1])]),
  ([1,6,3,8,5,2,9,7,4],[([],.ordinary,[1,0,2,0,1,2,0,1,0,1,2,0,1,0,1,0,2,0,2,2,1,1,2,0,1,2,2])]),
  ([1,6,3,9,4,7,2,8,5],[([],.ordinary,[1,0,1,0,2,1,0,2,0,0,1,0,2,0,1,2,0,1,2,2,2,2,1,0,2,1,1])]),
  ([1,6,3,9,5,2,8,4,7],[([],.ordinary,[1,2,0,1,0,1,0,2,0,1,0,2,0,1,2,0,1,0,2,0,1,2,2,2,2,1,1])]),
  ([1,6,3,9,5,7,2,4,8],[([],.ordinary,[0,1,0,1,0,2,0,1,2,2,0,1,0,1,0,2,1,0,1,2,2,2,2,1,1,2,0])]),
  ([1,6,3,9,5,8,2,4,7],[([],.ordinary,[1,2,0,1,0,1,0,2,0,1,0,2,0,1,2,0,1,0,2,0,1,2,2,2,2,1,1])]),
  ([1,6,3,9,5,8,2,7,4],[([],.ordinary,[1,0,1,0,2,0,1,2,0,0,1,0,2,0,1,2,0,1,2,2,2,2,1,1,2,0,1])]),
  ([1,6,3,9,7,4,2,8,5],[([],.ordinary,[0,1,0,1,0,2,1,0,2,2,1,0,2,0,1,0,1,0,1,2,2,2,2,1,0,2,1])])]
def part9_9_8 : Book := [
  ([1,6,3,9,7,5,2,8,4],[([],.ordinary,[1,0,1,0,2,1,0,2,0,0,1,0,2,1,0,2,0,1,2,2,2,2,1,0,2,1,1])]),
  ([1,6,4,8,2,5,9,7,3],[([],.ordinary,[1,2,0,1,0,1,0,2,0,1,0,2,0,1,2,0,1,0,2,0,1,2,2,2,2,1,1])]),
  ([1,6,4,9,7,2,5,8,3],[([],.ordinary,[1,0,2,0,1,0,1,0,2,1,0,2,0,1,0,1,0,2,0,2,1,1,2,2,2,2,1])]),
  ([1,6,8,3,5,9,2,7,4],[([],.ordinary,[1,0,2,0,1,2,0,1,0,0,2,0,1,0,1,0,2,1,2,2,1,1,2,0,1,2,2])]),
  ([1,6,9,3,5,8,2,7,4],[([],.ordinary,[1,0,2,0,1,0,1,0,2,1,0,2,0,1,0,1,0,2,0,2,1,1,2,2,2,2,1])]),
  ([1,6,9,3,7,2,5,8,4],[([],.ordinary,[1,0,2,0,1,0,1,0,2,1,0,2,0,1,0,1,0,2,0,2,1,1,2,2,2,2,1])]),
  ([1,6,9,3,8,5,2,7,4],[([],.ordinary,[1,0,2,0,1,0,1,0,2,1,0,2,0,1,0,1,0,2,0,2,1,1,2,2,2,2,1])]),
  ([1,7,2,5,8,3,6,9,4],[([],.ordinary,[0,1,2,0,1,0,1,0,2,2,1,0,2,0,1,0,1,0,1,2,0,1,2,2,2,2,1])])]
def part9_9_9 : Book := [
  ([1,7,2,5,8,3,9,6,4],[([],.ordinary,[0,1,2,0,1,0,1,0,2,2,1,0,2,0,1,0,1,0,1,2,0,1,2,2,2,2,1])]),
  ([1,7,2,5,9,6,3,8,4],[([],.ordinary,[0,1,2,0,1,0,1,0,2,2,1,0,2,0,1,0,1,0,1,2,0,1,2,2,2,2,1])]),
  ([1,7,3,5,9,2,6,8,4],[([],.ordinary,[0,1,0,2,0,1,2,0,1,1,0,1,0,2,1,0,2,0,2,2,2,1,1,2,0,1,2])]),
  ([1,7,3,6,9,2,5,8,4],[([],.ordinary,[2,1,0,2,0,1,0,1,0,0,1,0,1,0,2,1,0,2,1,0,2,1,1,2,2,2,2])]),
  ([1,7,3,6,9,4,8,2,5],[([],.ordinary,[2,0,1,0,1,0,2,0,1,2,0,1,0,1,0,2,0,1,0,1,2,2,2,2,1,1,2])]),
  ([1,7,3,6,9,5,2,8,4],[([],.ordinary,[1,0,2,0,1,2,0,1,0,0,2,0,1,2,0,1,0,1,2,2,1,1,2,0,1,2,2])]),
  ([1,7,3,8,5,2,6,9,4],[([],.ordinary,[2,0,1,0,1,0,2,1,0,0,1,0,1,0,2,0,1,2,1,1,2,2,2,2,1,0,2])]),
  ([1,7,3,8,5,2,9,6,4],[([],.ordinary,[1,0,2,0,1,2,0,1,0,1,2,0,1,0,1,0,2,0,2,2,1,1,2,0,1,2,2])])]
def part9_9_10 : Book := [
  ([1,7,3,9,5,2,8,6,4],[([],.ordinary,[0,1,0,2,0,1,2,0,1,1,0,1,0,2,0,1,2,0,2,2,2,1,1,2,0,1,2])]),
  ([1,7,3,9,6,2,5,8,4],[([],.ordinary,[0,1,0,2,1,0,2,0,1,1,0,1,0,2,1,0,2,0,2,2,2,1,0,2,1,1,2])]),
  ([1,7,3,9,6,4,2,8,5],[([],.ordinary,[0,2,0,1,2,0,1,0,1,1,0,2,0,1,2,0,1,0,2,1,1,2,0,1,2,2,2])]),
  ([1,7,4,2,8,5,9,3,6],[([],.ordinary,[0,2,0,1,0,1,0,2,1,1,0,2,0,1,2,0,1,0,2,1,1,2,2,2,2,1,0])]),
  ([1,7,4,2,8,6,3,9,5],[([],.ordinary,[1,0,1,0,2,1,0,2,0,1,0,1,0,2,1,0,2,0,2,2,2,2,1,0,2,1,1])]),
  ([1,7,4,2,9,6,3,8,5],[([],.ordinary,[0,1,0,2,1,0,2,0,1,0,2,0,1,0,1,0,2,1,2,2,2,1,0,2,1,1,2])]),
  ([1,7,4,8,2,5,9,3,6],[([],.ordinary,[0,2,0,1,0,1,0,2,1,1,0,2,0,1,2,0,1,0,2,1,1,2,2,2,2,1,0])]),
  ([1,7,4,8,2,5,9,6,3],[([],.ordinary,[1,0,1,0,2,1,0,2,0,0,2,0,1,2,0,1,0,1,2,2,2,2,1,0,2,1,1])])]
def part9_9_11 : Book := [
  ([1,7,4,8,2,6,3,9,5],[([],.ordinary,[0,1,0,2,1,0,2,0,1,1,2,0,1,0,1,0,2,0,2,2,2,1,0,2,1,1,2])]),
  ([1,7,4,9,2,6,8,3,5],[([],.ordinary,[0,1,0,2,1,0,2,0,1,1,2,0,1,0,1,0,2,0,2,2,2,1,0,2,1,1,2])]),
  ([1,7,4,9,3,6,2,8,5],[([],.ordinary,[0,2,1,0,2,0,1,0,1,1,0,2,1,0,2,0,1,0,2,1,0,2,1,1,2,2,2])]),
  ([1,7,4,9,3,6,8,2,5],[([],.ordinary,[2,0,1,0,1,0,2,0,1,2,0,1,0,1,0,2,0,1,0,1,2,2,2,2,1,1,2])]),
  ([1,7,4,9,5,2,8,3,6],[([],.ordinary,[0,2,0,1,0,1,0,2,1,1,0,2,0,1,2,0,1,0,2,1,1,2,2,2,2,1,0])]),
  ([1,7,4,9,5,2,8,6,3],[([],.ordinary,[1,0,2,0,1,0,1,0,2,1,0,2,0,1,0,1,0,2,0,2,1,1,2,2,2,2,1])]),
  ([1,7,4,9,6,2,8,5,3],[([],.ordinary,[1,0,2,0,1,0,1,0,2,1,0,2,0,1,0,1,0,2,0,2,1,1,2,2,2,2,1])]),
  ([1,7,4,9,6,3,8,2,5],[([],.ordinary,[2,0,1,0,1,0,2,0,1,2,0,1,0,1,0,2,0,1,0,1,2,2,2,2,1,1,2])])]
def part9_9_12 : Book := [
  ([1,7,5,2,8,3,6,9,4],[([],.ordinary,[2,0,1,0,1,0,2,1,0,0,1,0,1,0,2,0,1,2,1,1,2,2,2,2,1,0,2])]),
  ([1,7,5,2,8,4,9,6,3],[([],.ordinary,[0,1,0,1,0,2,0,1,2,0,1,2,0,1,0,1,0,2,1,2,2,2,2,1,1,2,0])]),
  ([1,7,5,2,9,6,3,8,4],[([],.ordinary,[0,1,0,2,1,0,2,0,1,0,2,0,1,0,1,0,2,1,2,2,2,1,0,2,1,1,2])]),
  ([1,7,5,3,9,6,2,8,4],[([],.ordinary,[1,0,2,1,0,2,0,1,0,0,2,1,0,2,0,1,0,1,2,2,1,0,2,1,1,2,2])]),
  ([1,8,3,6,9,4,2,7,5],[([],.ordinary,[2,0,1,0,1,0,2,0,1,2,0,1,0,1,0,2,0,1,0,1,2,2,2,2,1,1,2])]),
  ([1,8,4,2,6,9,3,7,5],[([],.ordinary,[0,2,0,1,0,1,0,2,1,0,1,0,2,1,0,2,0,1,2,1,1,2,2,2,2,1,0])]),
  ([1,8,4,2,7,5,9,3,6],[([],.ordinary,[2,1,0,2,0,1,0,1,0,2,0,1,0,1,0,2,1,0,1,0,2,1,1,2,2,2,2])]),
  ([1,8,5,2,6,9,3,7,4],[([],.ordinary,[0,2,0,1,2,0,1,0,1,1,0,1,0,2,1,0,2,0,2,1,1,2,0,1,2,2,2])])]
def part9_9_13 : Book := [
  ([1,8,5,2,7,3,9,6,4],[([],.ordinary,[2,1,0,2,0,1,0,1,0,2,0,1,0,1,0,2,1,0,1,0,2,1,1,2,2,2,2])]),
  ([1,8,5,2,7,4,9,6,3],[([],.ordinary,[2,1,0,2,0,1,0,1,0,2,0,1,0,1,0,2,1,0,1,0,2,1,1,2,2,2,2])]),
  ([1,8,5,3,9,6,2,7,4],[([],.ordinary,[2,0,1,0,1,0,2,0,1,2,0,1,0,1,0,2,0,1,0,1,2,2,2,2,1,1,2])]),
  ([1,8,6,3,9,5,2,7,4],[([],.ordinary,[2,0,1,0,1,0,2,0,1,2,0,1,0,1,0,2,0,1,0,1,2,2,2,2,1,1,2])])]
def book9_9 : Book := part9_9_0 ++ part9_9_1 ++ part9_9_2 ++ part9_9_3 ++ part9_9_4 ++ part9_9_5 ++ part9_9_6 ++ part9_9_7 ++ part9_9_8 ++ part9_9_9 ++ part9_9_10 ++ part9_9_11 ++ part9_9_12 ++ part9_9_13

def part11_11_0 : Book := [
  ([1,4,7,10,2,5,8,11,3,6,9],[([],.ordinary,[1,0,1,2,0,1,2,1,0,1,2,2,0,1,0,1,0,1,2,1,2,1,0,2,2,0,1,2,0,0,2,2,0])]),
  ([1,5,9,2,6,10,3,7,11,4,8],[([],.ordinary,[2,0,1,0,1,0,1,2,1,2,1,1,0,1,2,0,1,2,1,0,1,2,0,1,2,2,2,2,2,0,0,0,0])]),
  ([1,8,4,11,7,3,10,6,2,9,5],[([],.ordinary,[1,2,1,2,1,0,1,0,1,0,2,1,0,1,2,0,1,2,1,0,1,2,0,0,0,0,0,2,2,2,2,2,1])]),
  ([1,9,6,3,11,8,5,2,10,7,4],[([],.ordinary,[1,0,1,2,0,1,2,1,0,1,2,1,2,1,2,1,0,1,0,1,0,2,0,2,2,0,1,2,0,0,2,2,0])])]
def book11_11 : Book := part11_11_0

end Packing.Local
end

/- 54. Packing/Incidence.lean -/
section
/-! Reflection for the local coloring checks. Bit 4v+a records
an incidence of color a at the vertex v. -/
namespace Packing.Local
variable {g : Graph} {p q : Edge × Nat} {s r t i j : Nat}

def ink (p : Edge × Nat) : Nat :=
  (1 <<< (4*p.1.1 + p.2)) ||| (1 <<< (4*p.1.2 + p.2))

theorem bit (p : Edge × Nat) (i : Nat) : (ink p).testBit i = true ↔
    4*p.1.1 + p.2 = i ∨ 4*p.1.2 + p.2 = i := by
  simp [ink,Nat.testBit_or,Nat.shiftLeft_eq,Nat.testBit_two_pow]

def Clear (s r : Nat) := s &&& r = 0

theorem Clear.iff : Clear s r ↔ ∀ i, s.testBit i = true → r.testBit i ≠ true := by
  constructor
  · intro eq i a b
    have h := congrArg (fun x => Nat.testBit x i) (show s &&& r = 0 from eq)
    simp [Nat.testBit_and,a,b] at h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.zero_testBit]
    exact Bool.eq_false_iff.mpr (fun k => h i (Bool.and_eq_true _ _ |>.mp k).1
      (Bool.and_eq_true _ _ |>.mp k).2)

theorem clear_or : Clear s (r ||| t) ↔ Clear s r ∧ Clear s t := by
  simp only [Clear.iff,Nat.testBit_or,Bool.or_eq_true,ne_eq,not_or,forall_and]

theorem clear_hit (h : Clear (ink p) (ink q)) (eq : p.2 = q.2) :
    disjoint p.1 q.1 = true := by
  have sep : ∀ x y, (p.1.1 = x ∨ p.1.2 = x) → (q.1.1 = y ∨ q.1.2 = y) → x ≠ y := by
    rintro x _ a b rfl
    apply Clear.iff.mp h (4*x+q.2)
    · rw [bit,eq]
      exact a.imp (fun k => by rw [k]) (fun k => by rw [k])
    · rw [bit]
      exact b.imp (fun k => by rw [k]) (fun k => by rw [k])
  simp only [disjoint,touches,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne]
  grind

def scan (g : Graph) : List (Edge × Nat) → Nat → Bool
  | [], _ => true
  | p :: l, seen =>
    (if p.2 == 3 then l.all (pairOK g p) else (ink p &&& seen) == 0) &&
      scan g l (seen ||| ink p)

theorem scan_ok {l} (h : scan g l s = true) : checkPairs g l = true ∧
    ∀ p ∈ l, p.2 ≠ 3 → Clear (ink p) s := by
  induction l generalizing s with
  | nil => simp [checkPairs]
  | cons p l ih =>
    rw [scan,Bool.and_eq_true] at h
    obtain ⟨rest,clean⟩ := ih h.2
    rw [checkPairs,Bool.and_eq_true]
    refine ⟨⟨?_,rest⟩,?_⟩
    · by_cases hs : p.2 = 3
      · simpa [hs] using h.1
      apply List.all_eq_true.mpr
      intro q hq
      by_cases same : p.2 = q.2
      · have eq := (clear_or.mp (clean q hq (same ▸ hs))).2
        have dis := clear_hit (show Clear (ink p) (ink q) by
          rw [Clear,Nat.and_comm]; exact eq) same
        simp [pairOK,←same,hs,dis]
      · simp [pairOK,same]
    · intro q hq ne
      rcases List.mem_cons.mp hq with rfl|hq
      · simpa only [beq_iff_eq,if_neg ne] using h.1
      exact (clear_or.mp (clean q hq ne)).1

def verifyPaint (g : Graph) (c : List Nat) : Bool :=
  g.length == c.length && c.count 3 ≤ 2 && c.all (· ≤ 3) && scan g (g.zip c) 0

theorem verifies {c} (h : verifyPaint g c = true) : packing g c = true :=
  Bool.and_eq_true _ _ |>.mpr ⟨(Bool.and_eq_true _ _ |>.mp h).1,
    (scan_ok (Bool.and_eq_true _ _ |>.mp h).2).1⟩

end Packing.Local
end

/- 55. Network/Actions.lean -/
section
/-!
A second finite check, this time in all orientations. This avoids
putting any assumption on how the symmetry reduction or the export
program acts on colors, chords, and the order of boundary slots.
-/
namespace Packing.Local
open Packing.Dense

def loose (w : Word) (i : Nat) : Bool :=
  if i < w.length then w[i]? == some 0 else !(w.contains (i+1-w.length))

def allowedChords (m : Nat) (w : Word) :=
  candidates w.length ((List.range (w.length+m)).filter (loose w))

def coversPorts (n : Nat) (g : Graph) (vs : List Nat) : Bool :=
  (List.range n).all fun i => vs.contains i || fullAt n g i

def pairPorts (n : Nat) (g : Graph) (vs : List Nat) : Bool :=
  match vs with
  | [i,j] => decide (3 ≤ n) && decide (i < n) && decide (j < n) && i != j &&
    (nbrs n g i).length == 2 && (nbrs n g j).length == 2
  | _ => false

/-- A local port is needed at every vertex without three internal neighbors. -/
def openVertices (n : Nat) (g : Graph) :=
  (List.range n).filter fun i => !(fullAt n g i)

theorem covers (n : Nat) (g : Graph) : coversPorts n g (openVertices n g) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  by_cases h : fullAt n g i = true
  · simp [h]
  rw [Bool.or_eq_true]
  exact .inl (List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hi,by simp [h]⟩))

def cert (n : Nat) (g : Graph) (a : Action) (c : List Nat) :=
  let vs := openVertices n g
  match a with
  | .P => n == 10 && renameOK 10 P g (fun i => c[i]?.getD 10)
  | .T => n == 12 && renameOK 12 T g (fun i => c[i]?.getD 12)
  | .reduce => pairPorts n g vs && verifyPaint g c &&
      c.count 3 == 1 && boundary g c vs true && buffer g c vs
  | .ordinary | .pack => verifyPaint g c && boundary g c vs false

def entryValid (m : Nat) (w : Word) (ch : Graph) (r : Entry) : Bool :=
  r.1 == ch && cert (w.length+m) (base m w ++ ch) r.2.1 r.2.2

def wordValid (m : Nat) (w : Word) (entries : List Entry) : Bool :=
  (matchings (allowedChords m w)).all fun ch => entries.any (entryValid m w ch)

def sectionBook : Nat → Nat → Book
  | 5, 5 => book5_5
  | 5, 7 => book5_7
  | 5, 9 => book5_9
  | 7, 7 => book7_7
  | 7, 9 => book7_9
  | 9, 9 => book9_9
  | 11, 11 => book11_11
  | _, _ => []

def checked (m : Nat) (pages : Book) := pages.all (fun r => wordValid m r.1 r.2)

theorem checked_append (m : Nat) (a b : Book) :
    checked m (a ++ b) = (checked m a && checked m b) := List.all_append

def validated (n m : Nat) :=
  let pages := sectionBook n m
  (orbitWords n m).all (fun w => (pages.map Prod.fst).contains w) &&
    checked m pages

theorem action (tested : (sizes.all fun p => validated p.1 p.2) = true)
    {n m : Nat} {w : Word} {ch : Graph}
    (size : (n,m) ∈ sizes) (orbit : w ∈ orbitWords n m)
    (matching : ch ∈ matchings (allowedChords m w)) :
    ∃ a c, cert (w.length+m) (base m w ++ ch) a c = true := by
  have h : validated n m = true := List.all_eq_true.mp tested _ size
  obtain ⟨mem,ok⟩ := andTrue h
  obtain ⟨⟨u,l⟩,ml,eq⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp mem w orbit))
  change u = w at eq
  subst u
  have test : wordValid m w l = true := List.all_eq_true.mp ok _ ml
  obtain ⟨r,_,good⟩ := List.any_eq_true.mp (List.all_eq_true.mp test _ matching)
  exact ⟨_,_,(andTrue good).2⟩

#print axioms action
end Packing.Local
end

/- 56. Network/GapData.lean -/
section
-- Generated by src/export_gaps.py. Checked in Network.GapTest.
namespace Packing.Gaps
open Dense Local

abbrev Options := List (Bool × List Nat)

def data : List (Word × Graph × Nat × Options) := [
  ([0,0,1,3,0],[],6,[(false,[1,2,1,3,2,2,0,1,2,1,0,2]),
    (false,[1,2,1,0,2,2,0,1,2,1,0,2]),
    (false,[2,0,1,2,1,0,2,1,2,1,2,0]),
    (false,[1,2,0,1,2,2,0,1,2,0,1,2]),
    (false,[2,1,0,2,1,0,2,0,2,1,2,1])]),
  ([0,0,1,3,0],[(1,4)],6,[(false,[1,2,1,3,2,2,0,1,2,1,0,2,0]),
    (false,[1,2,0,1,2,2,0,1,2,0,1,2,0]),
    (false,[2,1,0,2,1,0,2,0,2,1,2,1,0])]),
  ([0,0,1,3,0],[(1,4),(6,8)],0,[(false,[2,1,0,2,1,0,2,0,2,1,2,1,0,1])]),
  ([0,0,1,3,0],[(1,4),(6,9)],0,[(false,[2,1,0,2,1,1,0,2,1,0,2,1,0,2])]),
  ([0,0,1,3,0],[(6,8)],0,[(false,[2,1,0,2,1,0,2,0,2,1,2,1,1])]),
  ([0,0,1,3,0],[(6,9)],0,[(false,[2,1,0,2,1,1,0,2,1,0,2,1,2])]),
  ([0,0,1,3,0,4,2,5,0],[],0,[(false,[1,2,0,2,1,0,2,1,2,0,2,0,1,2,1,1,2,1,0])]),
  ([0,0,1,3,0,4,2,5,0],[(1,4)],0,[(false,[1,2,0,2,1,0,2,1,2,0,2,0,1,2,1,1,2,1,0,0])]),
  ([0,0,1,3,0,4,2,5,0],[(1,8)],0,[(false,[1,2,0,2,1,0,2,1,2,0,2,0,1,2,1,1,2,1,0,0])]),
  ([0,0,1,3,0,4,2,5,0],[(4,8)],0,[(false,[1,2,0,2,1,0,2,1,2,0,2,0,1,2,1,1,2,1,0,0])]),
  ([0,0,1,3,0,5,2,4,0],[],0,[(false,[1,2,0,1,2,0,2,1,2,2,0,1,2,0,1,2,1,1,0])]),
  ([0,0,1,3,0,5,2,4,0],[(1,4)],0,[(false,[1,2,0,1,2,0,2,1,2,2,0,1,2,0,1,2,1,1,0,0])]),
  ([0,0,1,3,0,5,2,4,0],[(1,8)],0,[(false,[1,2,0,1,2,0,2,1,2,2,0,1,2,0,1,2,1,1,0,0])]),
  ([0,0,1,3,0,5,2,4,0],[(4,8)],0,[(false,[1,2,0,1,2,0,2,1,2,2,0,1,2,0,1,2,1,1,0,0])]),
  ([0,0,1,3,5,0,2,4,0],[],0,[(false,[2,1,2,0,2,1,0,2,1,1,0,2,0,2,0,1,1,2,1])]),
  ([0,0,1,3,5,0,2,4,0],[(1,5)],0,[(false,[2,1,2,0,2,1,0,2,1,1,0,2,0,2,0,1,1,2,1,0])]),
  ([0,0,1,3,5,0,2,4,0],[(1,8)],0,[(false,[2,1,2,0,2,1,0,2,1,1,0,2,0,2,0,1,1,2,1,0])]),
  ([0,0,1,3,5,0,2,4,0],[(5,8)],0,[(false,[2,1,2,0,2,1,0,2,1,1,0,2,0,2,0,1,1,2,1,0])]),
  ([0,0,1,3,5,0,4,2,0],[],0,[(false,[2,1,2,0,1,2,0,2,1,2,0,2,0,1,0,1,2,1,1])]),
  ([0,0,1,3,5,0,4,2,0],[(1,5)],0,[(false,[2,1,2,0,1,2,0,2,1,2,0,2,0,1,0,1,2,1,1,0])]),
  ([0,0,1,3,5,0,4,2,0],[(1,8)],0,[(false,[2,1,2,0,1,2,0,2,1,2,0,2,0,1,0,1,2,1,1,0])]),
  ([0,0,1,3,5,0,4,2,0],[(5,8)],0,[(false,[2,1,2,0,1,2,0,2,1,2,0,2,0,1,0,1,2,1,1,0])]),
  ([0,0,1,3,5,2,0],[],10,[(false,[2,1,0,2,3,2,1,0,2,0,2,1,2,1,0,1]),
    (true,[2,1,0,2,3,2,0,0,2,0,2,1,2,1,0,1]),
    (true,[0,2,0,3,2,1,2,2,1,0,2,0,1,2,1,0])]),
  ([0,0,1,3,5,2,0],[(1,6)],10,[(false,[2,1,0,2,3,2,1,0,2,0,2,1,2,1,0,1,0])]),
  ([0,0,1,4,0],[],9,[(false,[1,2,1,3,2,1,2,1,0,2,0,2]),
    (false,[1,2,1,0,2,1,2,1,0,2,0,2]),
    (false,[2,0,1,2,1,1,2,1,2,0,2,0]),
    (false,[1,2,0,1,2,0,2,1,0,2,1,2]),
    (false,[2,1,0,2,1,1,2,0,2,0,2,1])]),
  ([0,0,1,4,0],[(1,4)],9,[(false,[1,2,1,3,2,1,2,1,0,2,0,2,0]),
    (false,[1,2,0,1,2,0,2,1,0,2,1,2,0]),
    (false,[2,1,0,2,1,1,2,0,2,0,2,1,0])]),
  ([0,0,1,4,0],[(1,4),(6,9)],0,[(false,[2,1,0,2,1,0,1,2,0,1,2,1,0,2])]),
  ([0,0,1,4,0],[(1,4),(7,9)],0,[(false,[2,1,0,2,1,1,2,0,2,0,2,1,0,1])]),
  ([0,0,1,4,0],[(6,9)],0,[(false,[2,1,0,2,1,0,1,2,0,1,2,1,2])]),
  ([0,0,1,4,0],[(7,9)],0,[(false,[2,1,0,2,1,1,2,0,2,0,2,1,1])]),
  ([0,0,1,4,0,2,5,3,0],[],0,[(false,[1,2,0,1,2,0,2,1,2,0,2,1,0,2,1,2,1,1,0])]),
  ([0,0,1,4,0,2,5,3,0],[(1,4)],0,[(false,[1,2,0,1,2,0,2,1,2,0,2,1,0,2,1,2,1,1,0,0])]),
  ([0,0,1,4,0,2,5,3,0],[(1,8)],0,[(false,[1,2,0,1,2,0,2,1,2,0,2,1,0,2,1,2,1,1,0,0])]),
  ([0,0,1,4,0,2,5,3,0],[(4,8)],0,[(false,[1,2,0,1,2,0,2,1,2,0,2,1,0,2,1,2,1,1,0,0])]),
  ([0,0,1,4,0,3,5,2,0],[],0,[(false,[1,2,0,2,1,0,2,1,2,2,1,0,2,0,1,1,2,1,0])]),
  ([0,0,1,4,0,3,5,2,0],[(1,4)],0,[(false,[1,2,0,2,1,0,2,1,2,2,1,0,2,0,1,1,2,1,0,0])]),
  ([0,0,1,4,0,3,5,2,0],[(1,8)],0,[(false,[1,2,0,2,1,0,2,1,2,2,1,0,2,0,1,1,2,1,0,0])]),
  ([0,0,1,4,0,3,5,2,0],[(4,8)],0,[(false,[1,2,0,2,1,0,2,1,2,2,1,0,2,0,1,1,2,1,0,0])]),
  ([0,0,1,4,2,0,3,5,0],[],0,[(false,[2,1,2,0,1,2,0,2,1,1,0,2,0,2,0,1,2,1,1])]),
  ([0,0,1,4,2,0,3,5,0],[(1,5)],0,[(false,[2,1,2,0,1,2,0,2,1,1,0,2,0,2,0,1,2,1,1,0])]),
  ([0,0,1,4,2,0,3,5,0],[(1,8)],0,[(false,[2,1,2,0,1,2,0,2,1,1,0,2,0,2,0,1,2,1,1,0])]),
  ([0,0,1,4,2,0,3,5,0],[(5,8)],0,[(false,[2,1,2,0,1,2,0,2,1,1,0,2,0,2,0,1,2,1,1,0])]),
  ([0,0,1,4,2,0,5,3,0],[],0,[(false,[2,1,2,0,2,1,0,2,1,2,0,2,0,1,0,1,1,2,1])]),
  ([0,0,1,4,2,0,5,3,0],[(1,5)],0,[(false,[2,1,2,0,2,1,0,2,1,2,0,2,0,1,0,1,1,2,1,0])]),
  ([0,0,1,4,2,0,5,3,0],[(1,8)],0,[(false,[2,1,2,0,2,1,0,2,1,2,0,2,0,1,0,1,1,2,1,0])]),
  ([0,0,1,4,2,0,5,3,0],[(5,8)],0,[(false,[2,1,2,0,2,1,0,2,1,2,0,2,0,1,0,1,1,2,1,0])]),
  ([0,0,1,4,2,5,0],[],9,[(false,[2,1,0,2,3,2,1,1,2,0,2,0,2,1,0,1]),
    (true,[2,1,0,2,3,2,0,1,2,0,2,0,2,1,0,1]),
    (true,[0,2,0,3,2,1,2,0,2,0,1,2,1,2,1,0])]),
  ([0,0,1,4,2,5,0],[(1,6)],9,[(false,[2,1,0,2,3,2,1,1,2,0,2,0,2,1,0,1,0])])]

end Packing.Gaps
end

/- 57. Network/GapTest.lean -/
section
/-! For each legal matching either the common color at all ports
suffices or an interchange begins at s. A path reaching no further
port is encoded by t = s. The independent switch at zero is optional. -/
namespace Packing.Gaps
open Dense Local

def atPort (s t : Nat) (flip : Bool) (i : Nat) : Nat :=
  if i = 0 then (if flip then 1 else 0) else (if i = s ∨ i = t then 1 else 0)

def fresh (g : Graph) (ports : List Nat) (s t : Nat) (flip : Bool) (c : List Nat) :=
  ports.all fun i => (g.zip c).all fun (e,a) =>
    !touches e i || a != atPort s t flip i

def Ready (g : Graph) (ports : List Nat) (s t : Nat) :=
  ∃ flip c, packing g c = true ∧ c.count 3 ≤ 1 ∧ fresh g ports s t flip c = true

def response (g : Graph) (ports : List Nat) (s t : Nat) (options : Options) : Bool :=
  options.any fun (flip,c) =>
    packing g c && c.count 3 ≤ 1 && fresh g ports s t flip c

def testAt (n : Nat) (g : Graph) (ports : List Nat) (s : Nat) (options : Options) : Bool :=
  if s == 0 then response g ports 0 0 options
  else s < n && (nbrs n g s).length == 2 &&
    ports.all fun t => t == 0 || response g ports s t options

def caseOK (w : Word) (ch : Graph) : Bool :=
  let g := base 5 w ++ ch
  let n := w.length + 5
  let ports := unused n g
  coversPorts n g ports &&
    data.any fun (z,extra,s,ops) => z == w && extra == ch && testAt n g ports s ops

def possible (ch : Graph) : Bool :=
  ch.all fun e => e.1 != 0 && e.1+1 != e.2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
theorem all_cases :
    (words.all fun w => (matchings (allowedChords 5 w)).all fun ch =>
      !possible ch || caseOK w ch) = true := by
  decide +kernel

theorem response_ok {g : Graph} {ports : List Nat} {s t : Nat} {opts : Options}
    (h : response g ports s t opts = true) : Ready g ports s t := by
  obtain ⟨⟨flip,c⟩,_,ok⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨_,_,ok.1.1,ok.1.2,ok.2⟩

def Answers (n : Nat) (g : Graph) (ports : List Nat) : Prop :=
  coversPorts n g ports = true ∧
  (Ready g ports 0 0 ∨ ∃ s, s ≠ 0 ∧ s < n ∧ (nbrs n g s).length = 2 ∧
    ∀ t ∈ ports, t ≠ 0 → Ready g ports s t)

theorem certified {w : Word} {ch : Graph} (hw : w ∈ words)
    (hm : ch ∈ matchings (allowedChords 5 w)) (hp : possible ch = true) :
    Answers (w.length+5) (base 5 w ++ ch) (unused (w.length+5) (base 5 w ++ ch)) := by
  have v := List.all_eq_true.mp (List.all_eq_true.mp all_cases w hw) ch hm
  simp only [hp,Bool.not_true,Bool.false_or,caseOK,Bool.and_eq_true] at v
  refine ⟨v.1,?_⟩
  obtain ⟨⟨z,extra,s,ops⟩,_,ok⟩ := List.any_eq_true.mp v.2
  simp only [Bool.and_eq_true,beq_iff_eq,testAt] at ok
  have h := ok.2
  split at h
  · exact .inl (response_ok h)
  next nz =>
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    refine .inr ⟨s,nz,h.1.1,h.1.2,?_⟩
    intro t ht ne
    have u := List.all_eq_true.mp h.2 _ ht
    simp only [Bool.or_eq_true,beq_iff_eq] at u
    exact response_ok (u.resolve_left ne)

#print axioms certified
end Packing.Gaps
end

/- 58. Network/GapPath.lean -/
section
/-! The outside interchange in a rooted pair. Erase only the interior.
All vertices of the region are tips. The path starting at position zero
has a known second tip, namely the added leaf. -/
namespace Network.Net.Chart
open Hue Packing.Local Packing.Gaps
variable {V E : Type} {G : Net V E} {R : V → Prop} {n : Nat} {g : Graph}
  {D : G.Chart R n g} {u f : Paint E} {b : Hue} {x : V} {e : E}
  {s t i : Nat} {ports : List Nat}

structure Outside (D : G.Chart R n g) (u : Paint E) (b : Hue) : Prop where
  zero : 0 < n
  ne : X ≠ b
  proper : G.Proper u
  same : G.Common R u
  tip : ∀ i, i < n → G.Tip u X b (D.v i)
  tail : ∃ z, ¬R z ∧ G.Tip u X b z ∧
    ∀ y, G.Reach u X b y (D.v 0) → G.Reach u X b y z

theorem erase (hn : 0 < n) (pf : G.Proper f) (cf : G.Common R f)
    (a : G.Adj (D.v 0) x) (out : ¬R x) (h : G.Pendant x e) (he : f e = some b) :
    ∃ u, D.Outside u b ∧ ∀ d, ¬G.Interior R d → u d = f d := by
  classical
  obtain ⟨z,j,l⟩ := h.tip
  obtain ⟨p,k⟩ := a
  have inp := D.inside hn
  have np : ¬G.Interior R p := outer k.right out
  have pe : p ≠ e := by
    rintro rfl
    exact (D.site.good inp).1 ((k.rev.unique j) ▸ l)
  have fp := cf inp k.left np
  have ne := pf.diff k.right j.left pe fp he
  let v := fun d => if G.Interior R d then none else f d
  have keep : ∀ d, ¬G.Interior R d → v d = f d := fun _ t => if_neg t
  have old : ∀ {d a}, v d = some a → f d = some a := by
    intro d a eq
    unfold v at eq
    split at eq
    · contradiction
    exact eq
  have known : v e = some b := (keep _ (outer j.left out)).trans he
  have same : G.Common R v := fun _ _ r i t => (keep _ t).trans (cf r i t)
  refine ⟨v,⟨hn,ne,fun _ _ _ _ i j a b => pf i j (old a) (old b),same,?_,?_⟩,keep⟩
  · intro i hi
    right
    intro d ix col
    by_cases t : G.Interior R d
    · simp [v,t] at col
    exact ne (Option.some.inj ((same (D.inside hi) ix t).symm.trans col))
  have tip : G.Tip v X b z := by
    left
    intro d id eq
    rw [l _ _ id j.right,known] at eq
    exact ne (Option.some.inj eq.symm)
  refine ⟨z,fun hz => (D.site.good hz).1 l,tip,?_⟩
  intro y reach
  exact (reach.more ⟨_,k,.inl (same inp k.left np)⟩).more ⟨_,j,.inr known⟩

namespace Outside
variable (q : D.Outside u b)
include q

theorem initial (hi : i < n) (h : G.Reach u X b (D.v 0) (D.v i)) : i = 0 := by
  obtain ⟨z,oz,tz,trail⟩ := q.tail
  have hx := trail _ (Reach.self _ _ _ _ _)
  have diff : D.v 0 ≠ z := fun eq => oz (eq ▸ D.inside q.zero)
  rcases two_tips q.proper hx h (q.tip _ q.zero) tz (q.tip i hi) diff with eq|eq
  · exact D.inj hi q.zero eq
  exact False.elim (oz (eq ▸ D.inside hi))

theorem other (hs : s < n) (ns : s ≠ 0) :
    ¬ G.Reach u X b (D.v s) (D.v 0) := by
  intro h
  obtain ⟨z,oz,tz,trail⟩ := q.tail
  have diff := fun eq => ns (D.inj hs q.zero eq)
  rcases two_tips q.proper h (trail _ h) (q.tip _ hs) (q.tip _ q.zero) tz diff with eq|eq
  · exact oz (eq.symm ▸ D.inside hs)
  exact oz (eq.symm ▸ D.inside q.zero)

theorem partner (ls : D.ListsPorts ports) (hs : s < n) (ns : s ≠ 0)
    (count : (nbrs n g s).length = 2) :
    ∃ t ∈ ports, t ≠ 0 ∧ ∀ i ∈ ports, i < n →
      (G.Reach u X b (D.v s) (D.v i) ↔ i = s ∨ i = t) := by
  obtain ⟨e,is,oe⟩ := D.gate hs count
  by_cases hit : ∃ t ∈ ports, t < n ∧ t ≠ s ∧ G.Reach u X b (D.v s) (D.v t)
  · obtain ⟨t,mt,ht,nt,h⟩ := hit
    have nz : t ≠ 0 := by rintro rfl; exact q.other hs ns h
    have ne := fun eq => nt (D.inj ht hs (Eq.symm eq))
    refine ⟨t,mt,nz,?_⟩
    intro i _ hi
    constructor
    · intro r
      exact (two_tips q.proper h r (q.tip _ hs) (q.tip _ ht) (q.tip _ hi) ne).imp
        (D.inj hi hs) (D.inj hi ht)
    rintro (rfl|rfl)
    · exact Reach.self _ _ _ _ _
    exact h
  refine ⟨s,ls hs is oe,ns,?_⟩
  intro i mi hi
  constructor
  · exact fun r => .inl (Classical.byContradiction fun no => hit ⟨i,mi,hi,no,r⟩)
  rintro (rfl|rfl) <;> exact Reach.self _ _ _ _ _

end Outside
end Network.Net.Chart
end

/- 59. Network/ExpandLift.lean -/
section
namespace Network.Net
open Packing.Local
variable {V E : Type} {G : Net V E} {n i j : Nat} {g h : Graph}

namespace Triangle
variable (D : G.Triangle)

/-- Interpret the split on the labels of a cubic model of the smaller graph. -/
theorem model (U : D.reduced.Model n g) (hi : i < n) (atI : U.v i = D.x)
    (fi : full n g = true) (test : fitsSplit n g i h = true) :
    Nonempty (G.Model (n+2) h) := by
  let C := corner n i
  let p := seat n g i
  let v := fun j => if C j then D.anchor (U.v (p j)) else U.v j
  have check := fun j hj => andTrue (List.all_eq_true.mp test j (List.mem_range.mpr hj))
  have check₂ := fun j hj k hk => andTrue
    (List.all_eq_true.mp (check j hj).2 k (List.mem_range.mpr hk))
  have red : ∀ j, j < n+2 → C j = true → p j < n ∧ D.reduced.Adj D.x (U.v (p j)) := by
    intro j hj cj
    have r := (check j hj).1
    change corner n i j = true at cj
    simp only [cj,if_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at r
    exact ⟨r.1,atI ▸ U.preserve hi r.1 r.2⟩
  have blue : ∀ j, j < n+2 → C j = false → j < n ∧ ¬D.region (U.v j) := by
    intro j hj cj
    have r := (check j hj).1
    change corner n i j = false at cj
    simp [cj] at r
    have neq := fun (eq : U.v j = D.x) => r.2 (U.inj r.1 hi (eq.trans atI.symm))
    exact ⟨r.1,fun t => D.removed t neq
      (U.saturated r.1 (List.all_eq_true.mp fi j (List.mem_range.mpr r.1))).1⟩
  have distinct : ∀ ⦃j k⦄, j < n+2 → k < n+2 → v j = v k → j = k := by
    intro j k hj hk eq
    unfold v at eq
    cases cj : C j <;> cases ck : C k <;> simp only [cj,ck,Bool.false_eq_true,if_false,if_true] at eq
    · exact U.inj (blue j hj cj).1 (blue k hk ck).1 eq
    · exact False.elim ((blue j hj cj).2 (eq.symm ▸ (D.anchor_info (red k hk ck).2).1))
    · exact False.elim ((blue k hk ck).2 (eq ▸ (D.anchor_info (red j hj cj).2).1))
    · have same := U.inj (red j hj cj).1 (red k hk ck).1
        (D.anchor_inj (red j hj cj).2 (red k hk ck).2 eq)
      have r := (check₂ j hj k hk).1
      change corner n i j = true at cj
      change corner n i k = true at ck
      change seat n g i j = seat n g i k at same
      simpa [cj,ck,same] using r
  refine ⟨v,distinct,?_⟩
  intro j k hj hk he
  have r := (check₂ j hj k hk).2
  change (!h.contains (edge j k) ||
    if C j then (if C k then j != k else p j == k)
    else (if C k then p k == j else g.contains (edge j k))) = true at r
  change G.Adj (v j) (v k)
  unfold v
  cases cj : C j <;> cases ck : C k <;> simp [he,cj,ck] at r ⊢
  · obtain ⟨bj,tj⟩ := blue j hj cj
    obtain ⟨bk,tk⟩ := blue k hk ck
    exact D.exterior_adj tj tk (U.preserve bj bk r)
  · have ha := (D.anchor_info (red k hk ck).2).2.rev
    rw [r] at ha
    rw [r]
    exact ha
  · have ha := (D.anchor_info (red j hj cj).2).2
    rw [r] at ha
    rw [r]
    exact ha
  · apply D.adjacent (D.anchor_info (red j hj cj).2).1 (D.anchor_info (red k hk ck).2).1
    intro eq
    exact r (distinct hj hk (by simp [v,cj,ck,eq]))

theorem expandsP (conn : G.Connected) (hp : D.reduced.Petersen) : G.Tietze := by
  obtain ⟨U⟩ := hp
  obtain ⟨i,hi,eq⟩ := U.whole fullP (by decide) (D.fan.connected conn) _
    ⟨_,D.tripod.star.l⟩
  obtain ⟨W,hw⟩ := U.at_zero hi
  exact D.model W (by decide : 0 < 10) (hw.trans eq) fullP splitP

end Triangle

include G in
theorem at_most_one (M : Catalog E) {f : Paint E} (pf : G.Proper f)
    (le : M.cost f < 2) (no : ∀ x, G.Live x → ¬G.Leaf x) : G.Packing f := by
  refine ⟨pf,?_⟩
  intro e he x ix
  obtain ⟨good,safe⟩ := (no_leaves_site no).good (show G.Live x from ⟨_,ix⟩)
  refine ⟨good,safe,?_⟩
  intro d hd ne
  have sub : [e,d] ⊆ M.blanks f := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> simp [he,hd]
  have bad : 2 ≤ M.cost f := (Lists.size (by simp [ne]) sub).1
  omega

theorem Model.solved (U : G.Model n g) (fi : full n g = true) (pos : 0 < n)
    (conn : G.Connected) {c : List Nat} (ok : packing g c = true) (M : Catalog E) :
    G.Solved M := by
  intro f pf
  by_cases le : M.cost f < 2
  · exact ⟨f,at_most_one M pf le (fun _ => U.no_leaf fi pos conn),Nat.le_refl _⟩
  let D := U.chart fi pos conn
  let blank := fun _ : E => some Hue.X
  obtain ⟨h,ph⟩ := D.paint blank Palette.basic ok
  have fits : D.Fits blank Palette.basic [] false := fun _ e _ _ t =>
    False.elim (t (G.every_edge e))
  have P := ph.patch ok fits (by simp [boundary])
  have bound := P.increase M
  have zero : M.cost blank = 0 := by simp [Catalog.cost,Catalog.blanks,blank]
  have ct := (packing_data ok).2.1
  refine ⟨h,⟨P.proper_all ?_,?_⟩,by omega⟩
  · intro x hx e d a i
    exact False.elim (hx ⟨_,i⟩)
  · intro e he x i
    obtain ⟨good,safe⟩ := P.safe (G.every_edge _) he x i
    exact ⟨good,safe,fun d hd ne => P.far (G.every_edge _) he (G.every_edge _) hd ne x i⟩

namespace Triangle
variable (D : G.Triangle)

theorem expandsT (conn : G.Connected) (ht : D.reduced.Tietze) (M : Catalog E) : G.Solved M := by
  obtain ⟨U⟩ := ht
  obtain ⟨i,hi,eq⟩ := U.whole fullT (by decide) (D.fan.connected conn) _
    ⟨_,D.tripod.star.l⟩
  obtain ⟨fit,fi⟩ := andTrue (List.all_eq_true.mp splitT i (List.mem_range.mpr hi))
  obtain ⟨W⟩ := D.model U hi eq fullT fit
  obtain ⟨c,_,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp expandedTietze i (List.mem_range.mpr hi))
  exact W.solved fi (by decide) conn (andTrue h).1 M

#print axioms expandsP
#print axioms expandsT
end Triangle
end Network.Net
end

/- 60. Network/Critical.lean -/
section
/-! Minimal counterexample to the version with prescribed leaf colors.
A strict cost improvement may violate prescriptions. Equality after
projection and lifting forces their preservation in the smaller graph. -/
namespace Network.Net
variable {V E : Type} (G : Net V E) (N : Catalog V) (M : Catalog E)

/-- Convert the given minimum coloring and keep all its leaf colors. -/
def Realized (f : Paint E) :=
  ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f ∧ G.Pinned f g

def Reserved := ∀ f, G.Minimum M f → G.Realized M f

structure Critical (f : Paint E) : Prop where
  conn : G.Connected
  good : ¬G.Exceptional
  input : G.Minimum M f
  fail : ¬G.Realized M f
  small : ∀ H : Net V E, H.Connected → ¬H.Exceptional → H.order N < G.order N → H.Reserved M

variable {G N M} {f g : Paint E}

theorem Reserved.use (sol : G.Reserved M) (pf : G.Proper f) :
    ∃ h, G.Packing h ∧ M.cost h ≤ M.cost f ∧ (M.cost f ≤ M.cost h → G.Pinned f h) := by
  by_cases mf : G.Minimum M f
  · obtain ⟨h,p,le,keep⟩ := sol _ mf
    exact ⟨h,p,le,fun _ => keep⟩
  obtain ⟨u,mu⟩ := G.minimum M
  obtain ⟨h,p,le,_⟩ := sol _ mu
  refine ⟨h,p,Nat.le_trans le (mu.2 _ pf),?_⟩
  intro same
  have low := Nat.le_trans same le
  exact False.elim (mf ⟨pf,fun v pv => Nat.le_trans low (mu.2 _ pv)⟩)

theorem Reserved.solved (sol : G.Reserved M) : G.Solved M := by
  intro u pu
  obtain ⟨h,p,le,_⟩ := sol.use pu
  exact ⟨h,p,le⟩

theorem critical_of_failure (N : Catalog V) (conn : G.Connected) (ok : ¬G.Exceptional)
    (fail : ¬G.Reserved M) : ∃ H : Net V E, ∃ f, H.Critical N M f := by
  let Bad := fun H : Net V E => H.Connected ∧ ¬H.Exceptional ∧ ¬H.Reserved M
  obtain ⟨⟨H,h,k,m⟩,best⟩ := minimize (fun H : {L // Bad L} => H.val.order N)
    ⟨G,conn,ok,fail⟩
  have ex : ∃ f, H.Minimum M f ∧ ¬H.Realized M f := by
    exact Classical.byContradiction (fun no =>
      m (fun f mf => Classical.byContradiction (fun bad => no ⟨f,mf,bad⟩)))
  obtain ⟨f,mf,no⟩ := ex
  refine ⟨H,f,h,k,mf,no,?_⟩
  intro K cx good lt
  apply Classical.byContradiction
  exact fun bad => Nat.not_le_of_lt lt (best ⟨K,cx,good,bad⟩)

namespace Critical

theorem transfer (B : G.Critical N M f) (mg : G.Minimum M g) (keep : G.Pinned f g) :
    G.Critical N M g := by
  refine ⟨B.conn,B.good,mg,?_,B.small⟩
  rintro ⟨u,p,le,k⟩
  exact B.fail ⟨u,p,Nat.le_trans le (mg.2 _ B.input.1),keep.trans k⟩

theorem long {C : Type} {S : G.State C} (B : G.Critical N M S.f) (A : Family S)
    (bound : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f) : A.Long := by
  refine (A.long_or_triangle M bound).resolve_right ?_
  rintro ⟨D,u,pu,le,keep⟩
  have conn := D.fan.connected B.conn
  by_cases ex : D.reduced.Exceptional
  · rcases ex with hp|ht
    · exact B.good (.inr (D.expandsP B.conn hp))
    · obtain ⟨v,pv,cv⟩ := D.expandsT B.conn ht M S.f S.proper
      refine B.fail ⟨v,pv,cv,?_⟩
      intro x e i leaf
      have no : D.reduced.Exceptional := .inr ht
      have out := D.leaf_out leaf
      exact False.elim (no.no_leaf conn ⟨e,(D.fan.outside out).mpr i⟩ (D.fan.leaf out leaf))
  have smaller := B.small D.reduced conn ex (D.smaller N)
  obtain ⟨g,pg,cost,pin⟩ := smaller.use pu
  obtain ⟨v,pv,cv,eq⟩ := D.lift M pg
  have lower := B.input.2 v pv.1
  have k := pin (by omega)
  refine B.fail ⟨v,pv,by omega,keep.trans (Pinned.trans ?_ eq)⟩
  intro x e i leaf
  have out := D.leaf_out leaf
  exact k ((D.fan.outside out).mpr i) (D.fan.leaf out leaf)

#print axioms long
end Critical
end Network.Net
end

/- 61. Network/TwoPort.lean -/
section
/-! Reduction at a two-edge cut. The dummy leaf at the new vertex
turns the degree condition in the smaller graph into precisely the
two different ordinary colors needed on the boundary. -/
namespace Network.Net
open Packing.Local
variable {V E : Type} {G : Net V E} {R : V → Prop} {n : Nat} {g : Graph}
  {D : G.Chart R n g} {i j k : Nat} {f h : Paint E} {x y z : V} {e d l m : E}
  {M : Catalog E} {N : Catalog V}

/-- Two paid defects, with the same ordinary color on all edges out. -/
structure Paid (G : Net V E) (M : Catalog E) (R : V → Prop) (f : Paint E) : Prop where
  funds : G.Minimum M f ∧ G.Common R f ∧ ∃ l m,
    l ≠ m ∧ G.Interior R l ∧ G.Interior R m ∧ f l = none ∧ f m = none ∧ (∃ x, G.I x l)

def Patchable (G : Net V E) (R : V → Prop) :=
  ∀ f, G.Common R f → ∃ h, G.Patch R f h 2

theorem Patch.mono {a b : Nat} (p : G.Patch R f h a) (le : a ≤ b) :
    G.Patch R f h b := by
  obtain ⟨l,small,rest⟩ := p.cost
  exact ⟨p.agree,p.proper,⟨l,Nat.le_trans small le,rest⟩,p.safe,p.far⟩

theorem Minimum.same_cost {u : Paint E} (mf : G.Minimum M f) (pu : G.Proper u)
    (cost : M.cost u ≤ M.cost f) : G.Minimum M u :=
  ⟨pu,fun v pv => Nat.le_trans cost (mf.2 v pv)⟩

namespace Chart
theorem Painted.inside_far {c : List Nat} {P : Palette} {ports : List Nat} {diff : Bool}
    (ph : D.Painted f h c P) (ok : packing g c = true)
    (fits : D.Fits f P ports diff) (buf : buffer g c ports = true)
    (te : G.Interior R e) (he : h e = none) (ix : G.I x e) (oy : ¬R y) : ¬G.Close x y := by
  have rx := te _ ix
  have step : ∀ w, ¬R w → ¬G.Adj x w := by
    rintro w ow ⟨d,j⟩
    exact (ph.buffered ok fits buf te he ix rx j.left (outer j.right ow)).1 rfl
  rintro (eq|a|⟨z,a,b⟩)
  · exact oy (eq ▸ rx)
  · exact step _ oy a
  by_cases t : R z
  · obtain ⟨d,j⟩ := b
    exact (ph.buffered ok fits buf te he ix t j.left (outer j.right oy)).2 a
  · exact step _ t a

namespace Gates
variable (B : D.Gates i j e d)
include B

theorem push {u v : V} (F : G.Tripod R (D.v i) e d l u v (D.v j))
    (M : Catalog E) (pf : G.Proper f) (same : G.Common R f) (ne : l ≠ m)
    (il : G.Interior R l) (im : G.Interior R m) (hl : f l = none) (hm : f m = none) :
    ∃ t, F.fan.graph.Proper t ∧ M.cost t + 1 ≤ M.cost f ∧ G.Pinned f t := by
  let t := put f l (some Hue.Y)
  have keep : ∀ a, ¬G.Interior R a → t a = f a :=
    fun a o => put_off (e := l) (d := a) (fun eq => o (eq.symm ▸ il)) _ _
  have out : G.OutsideProper R t := by
    intro x r a b c ia ib ha hb
    rw [keep _ (outer ia r)] at ha
    rw [keep _ (outer ib r)] at hb
    exact pf ia ib ha hb
  have left := (keep _ B.outL).trans (same (D.inside B.left) B.first B.outL)
  have lost : ∀ a ∈ [l,m], G.Interior R a ∧ f a = none := by
    intro a ha
    simp at ha
    rcases ha with rfl|rfl <;> exact ⟨by assumption,by assumption⟩
  have arms : ∀ a, F.fan.arm a → a = e ∨ a = l ∨ a = d := fun _ h => h.imp_right Or.symm
  obtain ⟨a,pa,ca,agree⟩ := F.fan.drop_arm M [l,m] (by simp [ne]) lost out
    (fun a o => by rw [keep _ o]; exact id) arms left (put_at f l (some Hue.Y)) (by decide)
  change M.cost a + 2 ≤ M.cost f + 1 at ca
  refine ⟨a,pa,by omega,?_⟩
  intro x t' ix leaf
  have off := outer ix (show ¬R x from fun r => (D.site.good r).1 leaf)
  refine (agree t' off ?_).trans (keep t' off)
  rintro rfl
  have g := D.site.good (D.inside B.right)
  exact g.2 ⟨x,⟨_,B.second,ix,fun eq => g.1 (eq.symm ▸ leaf)⟩,leaf⟩

theorem pull_details {u v : V} (F : G.Tripod R (D.v i) e d l u v (D.v j))
    (M : Catalog E) (pack : F.fan.graph.Packing f) {c : List Nat} (ok : packing g c = true)
    (one : c.count 3 = 1) (bd : boundary g c [i,j] true = true)
    (buf : buffer g c [i,j] = true) :
    ∃ t, G.Packing t ∧ M.cost t ≤ M.cost f + 1 ∧ G.Pinned f t ∧ G.Patch R f t 1 := by
  have mark : F.fan.graph.Marked (D.v i) :=
    ⟨_,⟨_,F.lastLeg⟩,F.fan.pendant (D.inside B.right) B.distinct.symm⟩
  have ordinary : ∀ a, F.fan.graph.I (D.v i) a → ∃ t, f a = some t := by
    intro a ia
    cases ha : f a with
    | none => exact False.elim ((pack.2 _ ha _ ia).2.1 mark)
    | some t => exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := ordinary _ F.star.l
  obtain ⟨b,hb⟩ := ordinary _ F.star.m
  have diff := pack.1.diff F.star.l F.star.m B.edges ha hb
  let P : Palette := ⟨a,b,_,Hue.complete diff⟩
  have fits : D.Fits f P [i,j] true := B.fits ha hb
  obtain ⟨t,pt⟩ := D.paint f P ok
  have pat := pt.patch ok fits bd
  refine ⟨t,F.fan.lift pack pat ?_,by rw [← one]; exact pat.increase M,?_,by rw [←one]; exact pat⟩
  rotate_left
  · exact fun _ _ i leaf => pat.agree (outer i (fun r => (D.site.good r).1 leaf))
  intro r s tr hr ts hs x ix y iy
  apply pt.inside_far ok fits buf tr hr ix
  intro ry
  rcases B.only ry iy ts with rfl | rfl <;> grind

theorem pull {u v : V} (F : G.Tripod R (D.v i) e d l u v (D.v j))
    (M : Catalog E) (pack : F.fan.graph.Packing f) {c : List Nat} (ok : packing g c = true)
    (one : c.count 3 = 1) (bd : boundary g c [i,j] true = true)
    (buf : buffer g c [i,j] = true) :
    ∃ t, G.Packing t ∧ M.cost t ≤ M.cost f + 1 ∧ G.Pinned f t := by
  obtain ⟨t,p,cost,q,_⟩ := B.pull_details F M pack ok one bd buf
  exact ⟨t,p,cost,q⟩

theorem impossible (B0 : G.Critical N M f) (paid : G.Paid M R f) (size : 3 ≤ n)
    {c : List Nat} (ok : packing g c = true) (one : c.count 3 = 1)
    (bd : boundary g c [i,j] true = true) (buf : buffer g c [i,j] = true) : False := by
  obtain ⟨mf,same,l,m,ne,il,im,hl,hm,has⟩ := paid.funds
  obtain ⟨u,v,ou,ov,F⟩ := B.tripod il has
  obtain ⟨k,hk,ki,kj⟩ : ∃ k, k < n ∧ k ≠ i ∧ k ≠ j := by
    by_cases h : 0 = i ∨ 0 = j
    · by_cases w : 1 = i ∨ 1 = j
      · exact ⟨2,by omega,by omega,by omega⟩
      · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨0,by omega,by omega,by omega⟩
  have small := F.smaller N (D.inside hk) (fun h => ki (D.inj hk B.left h))
    (fun h => ou (h ▸ D.inside hk)) (fun h => ov (h ▸ D.inside hk))
    (fun h => kj (D.inj hk B.right h))
  have conn := F.fan.connected B0.conn
  have no : ¬ F.fan.graph.Exceptional := fun ex =>
    ex.no_leaf conn ⟨_,F.lastLeg.right⟩ (F.fan.pendant (D.inside B.right) B.distinct.symm)
  obtain ⟨w,pw,cw,keep⟩ := B.push F M mf.1 same ne il im hl hm
  obtain ⟨z,pz,cz,pin⟩ := (B0.small _ conn no small).use pw
  obtain ⟨t,pt,ct,agree⟩ := B.pull F M pz ok one bd buf
  have lower := mf.2 t pt.1
  have k := pin (by omega)
  refine B0.fail ⟨t,pt,by omega,keep.trans (Pinned.trans ?_ agree)⟩
  intro x a ia leaf
  have out : ¬R x := fun r => (D.site.good r).1 leaf
  exact k ((F.fan.outside out).mpr ia) (F.fan.leaf out leaf)

#print axioms impossible
end Gates
end Chart
end Network.Net
end

/- 62. Network/GapSwap.lean -/
section
/-! Combine the two disjoint interchanges and the checked response. -/
namespace Network.Net.Chart
open Hue Packing.Local Packing.Gaps
variable {V E : Type} {G : Net V E} {R : V → Prop} {n : Nat} {g : Graph}
  {D : G.Chart R n g} {u f v : Paint E} {b a : Hue} {x : V} {e d : E}
  {s t i : Nat} {ports c : List Nat} {flip : Bool} {P : Palette}

def Arranged (D : G.Chart R n g) (v : Paint E) (P : Palette)
    (ports : List Nat) (s t : Nat) (flip : Bool) :=
  ∀ ⦃i d⦄, i < n → G.I (D.v i) d → ¬G.Interior R d →
    i ∈ ports ∧ v d = P.use (atPort s t flip i)

theorem Outside.arrange (q : D.Outside u b) (ex : D.ExactEdges) (ans : Answers n g ports) :
    ∃ (v : Paint E) (P : Palette), ∃ s t flip c, G.Proper v ∧
      (∀ e, v e = none → u e = none) ∧ D.Arranged v P ports s t flip ∧
      packing g c = true ∧ c.count 3 ≤ 1 ∧ fresh g ports s t flip c = true := by
  have ls := D.lists ex ans.1
  have plan : ∃ (Q : V → Prop), ∃ s t, G.Closed u X b Q ∧ Ready g ports s t ∧
      ∀ i ∈ ports, i < n → (Q (D.v i) ↔ i ≠ 0 ∧ (i = s ∨ i = t)) := by
    rcases ans.2 with h | ⟨s,ns,hs,m,all⟩
    · exact ⟨fun _ => False,0,0,fun _ _ a _ => a,h,by simp⟩
    obtain ⟨t,mt,nt,eq⟩ := q.partner ls hs ns m
    refine ⟨_,s,t,reach_closed _ _ _ _ (D.v s),all _ mt nt,?_⟩
    intro i mi hi
    rw [eq _ mi hi]
    grind
  obtain ⟨Q,s,t,cl,⟨flip,c,pack,one,valid⟩,reach⟩ := plan
  let W := fun y => Q y ∨ flip = true ∧ G.Reach u X b (D.v 0) y
  have cw : G.Closed u X b W := by
    rintro y z (q'|⟨f,k⟩) next
    · exact .inl (cl q' next)
    exact .inr ⟨f,k.more next⟩
  let P : Palette := ⟨X,b,third X b,complete q.ne⟩
  refine ⟨G.interchange u X b W,P,s,t,flip,c,interchange_proper cw q.proper,
    fun _ => interchange_hole.mp,?_,pack,one,valid⟩
  intro i e hi ix oe
  have mi := ls hi ix oe
  have zero : G.Reach u X b (D.v 0) (D.v i) ↔ i = 0 :=
    ⟨q.initial hi,fun eq => eq ▸ Reach.self _ _ _ _ _⟩
  have orig := q.same (D.inside hi) ix oe
  have yes : W (D.v i) ↔ (i ≠ 0 ∧ (i = s ∨ i = t)) ∨ flip = true ∧ i = 0 := by
    unfold W
    rw [zero,reach _ mi hi]
  refine ⟨mi,?_⟩
  by_cases a : W (D.v i)
  · rw [interchange_in ix a,orig]
    have h : atPort s t flip i = 1 := by
      unfold atPort
      rw [yes] at a
      split <;> split <;> grind
    rw [h]
    simp [Palette.use,P]
  rw [interchange_out cw ix a,orig]
  have h : atPort s t flip i = 0 := by
    unfold atPort
    rw [yes] at a
    split <;> split <;> grind
  rw [h]
  rfl

theorem Painted.no_collision (p : D.Painted v f c P) (fit : D.Arranged v P ports s t flip)
    (valid : fresh g ports s t flip c = true) (rx : R x) (ie : G.I x e) (id : G.I x d)
    (inside : G.Interior R e) (out : ¬G.Interior R d)
    (fe : f e = some a) (fd : f d = some a) : False := by
  obtain ⟨i,hi,rfl⟩ := D.cover rx
  obtain ⟨mi,ext⟩ := fit hi id out
  obtain ⟨r,row,col⟩ := p.2 inside (.inl ⟨_,ie⟩)
  rw [col] at fe
  rw [p.1 out,ext] at fd
  have same := Palette.inj fe fd
  have test := List.all_eq_true.mp (List.all_eq_true.mp valid _ mi) _ row.mem
  simp [row.touches_at hi ie,same] at test

theorem Painted.arranged_proper (p : D.Painted v f c P) (ok : packing g c = true)
    (fit : D.Arranged v P ports s t flip) (valid : fresh g ports s t flip c = true)
    (pv : G.Proper v) : G.Proper f := by
  intro x e d a ie id fe fd
  by_cases te : G.Interior R e
  · by_cases td : G.Interior R d
    · obtain ⟨m,em,cm⟩ := p.2 te (.inl ⟨_,ie⟩)
      obtain ⟨l,dl,cl⟩ := p.2 td (.inl ⟨_,id⟩)
      rw [cm] at fe
      rw [cl] at fd
      exact em.unique dl (Palette.inj fe fd) (Palette.ordinary fe) ok ie id
    exact False.elim (p.no_collision fit valid (te _ ie) ie id te td fe fd)
  by_cases td : G.Interior R d
  · exact False.elim (p.no_collision fit valid (td _ id) id ie td te fd fe)
  rw [p.1 te] at fe
  rw [p.1 td] at fd
  exact pv ie id fe fd

theorem improve {M : Catalog E} (paid : G.Paid M R f) (ex : D.ExactEdges)
    (ans : Answers n g ports) (hn : 0 < n) (a : G.Adj (D.v 0) x)
    (out : ¬R x) (h : G.Pendant x e) (he : f e = some b) : False := by
  obtain ⟨pf,cf,l,m,lm,il,im,fl,fm,_⟩ := paid.funds
  obtain ⟨u,q,keep⟩ := erase hn pf.1 cf a out h he
  obtain ⟨v,P,s,t,flip,c,pv,same,fit,ok,one,valid⟩ := q.arrange ex ans
  obtain ⟨w,p⟩ := D.paint v P ok
  have opt := pf.2 w (p.arranged_proper ok fit valid pv)
  obtain ⟨added,count,sub⟩ := p.cost ok
  have bound : M.cost w + 2 ≤ M.cost f + added.length := by
    apply M.budget [l,m] added (by simp [lm]) (by simp [fl,fm])
    intro d hd
    by_cases it : G.Interior R d
    · exact .inl (sub it hd)
    rw [p.1 it] at hd
    have blank := same _ hd
    rw [keep d it] at blank
    refine .inr ⟨blank,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl) <;> contradiction
  omega

#print axioms improve
end Network.Net.Chart
end

/- 63. Network/Duo.lean -/
section
/-! Isolated pairs of dense cycles in the high coloring. -/
namespace Network.Net.Family
variable {V E C : Type} {G : Net V E} {S T : G.State C} {A : Family S}

/-- The pair is ordered only so that one side can be numbered first. -/
structure Duo (L : A.Long) where
  high : A.High
  a : C
  b : C
  left : L.layout.Dense a
  right : L.layout.Dense b
  part : L.layout.Partner a b

variable {L : A.Long} {k l : C} {p q : A.Slot} {x y z : V} {e d : E}

namespace Duo
variable (K : Duo L)

def ofIndex (k : C) := k = K.a ∨ k = K.b
def area (x : V) := ∃ p : A.Slot, K.ofIndex p.1 ∧ A.node p = x

theorem first : K.ofIndex K.a := .inl rfl
theorem second : K.ofIndex K.b := .inr rfl

theorem ne : K.a ≠ K.b := by
  obtain ⟨p,q,hp,hq,h⟩ := K.part
  exact fun eq => h.1 (hp.trans (eq.trans hq.symm))

def swap : Duo L where
  high := K.high
  a := K.b
  b := K.a
  left := K.right
  right := K.left
  part := by
    obtain ⟨p,q,hp,hq,h⟩ := K.part
    exact ⟨_,_,hq,hp,L.link_rev h⟩

theorem long_left : 5 ≤ (A.ring K.a).n := by
  obtain ⟨p,q,hp,_,h⟩ := K.part
  have touch : A.Interacts p.1 := ⟨_,_,.inl (L.direct h)⟩
  exact L K.a ((show p.1 = K.a from hp) ▸ touch)

theorem swap_area : K.swap.area = K.area := by
  funext x
  apply propext
  exact ⟨fun ⟨p,h,e⟩ => ⟨p,h.symm,e⟩,fun ⟨p,h,e⟩ => ⟨p,h.symm,e⟩⟩

theorem dense (h : K.ofIndex k) : L.layout.Dense k := by
  rcases h with rfl|rfl
  · exact K.left
  · exact K.right

theorem hue (h : K.ofIndex k) : A.hue k = Hue.X :=
  Hue.inj (L.layout.dense_info (L.rules K.high) (K.dense h)).1

theorem quiet (h : K.ofIndex p.1) : ¬ L.layout.Shared p ∧ ¬L.layout.mark p :=
  (L.layout.dense_info (L.rules K.high) (K.dense h)).2.1 p rfl

theorem target (hp : p.1 = K.a) (h : L.layout.link p q) : q.1 = K.b := by
  obtain ⟨d,_,all⟩ := (L.layout.dense_info (L.rules K.high) K.left).2.2
  obtain ⟨u,v,hu,hv,uv⟩ := K.part
  exact (all p q hp h).trans ((all _ _ hu uv).symm.trans hv)

theorem closed (hp : K.ofIndex p.1) (h : L.layout.link p q) : K.ofIndex q.1 := by
  rcases hp with a | b
  · exact .inr (K.target a h)
  · exact .inl (K.swap.target b h)

theorem from_node (h : K.ofIndex p.1) : K.area (A.node p) := ⟨_,h,rfl⟩
theorem index (h : K.area (A.node p)) : K.ofIndex p.1 := by
  obtain ⟨q,t,eq⟩ := h
  exact A.node_inj eq ▸ t

theorem from_on (h : K.ofIndex k) (m : (A.ring k).On x) : K.area x := by
  obtain ⟨i,rfl⟩ := m
  exact ⟨⟨k,i⟩,h,rfl⟩

theorem interior (h : K.ofIndex k) (m : (A.ring k).Has e) : G.Interior K.area e :=
  fun _ ix => K.from_on h ((A.ring k).has_on m ix)

theorem identify (J : Duo L) (hx : K.area x) (jx : J.area x) : K.area = J.area := by
  obtain ⟨p,hp,rfl⟩ := hx
  have jp := J.index jx
  have share : ∀ (D F : Duo L), D.ofIndex p.1 → F.ofIndex p.1 →
      ∀ k, D.ofIndex k → F.ofIndex k := by
    intro D F dp fp k dk
    have both : ∀ (U : Duo L), U.a = p.1 → U.ofIndex k → F.ofIndex k := by
      intro U eq uk
      rcases uk with h|h
      · rw [h,eq]; exact fp
      · obtain ⟨s,t,hs,ht,st⟩ := U.part
        change s.1 = U.a at hs
        change t.1 = U.b at ht
        have ns : F.ofIndex s.1 := (hs.trans eq).symm ▸ fp
        rw [h,← ht]
        exact F.closed ns st
    rcases dp with a|b
    · exact both D a.symm dk
    · exact both D.swap b.symm dk.symm
  funext v
  apply propext
  exact ⟨fun ⟨q,t,eq⟩ => ⟨q,share K J hp jp _ t,eq⟩,
    fun ⟨q,t,eq⟩ => ⟨q,share J K jp hp _ t,eq⟩⟩

theorem isolate (hp : K.ofIndex p.1) (near : G.Close (A.node p) (A.node q)) :
    K.ofIndex q.1 := by
  by_cases eq : p.1 = q.1
  · exact eq ▸ hp
  rcases L.conflict eq (L.layout.left p) (L.layout.left q) near with
    ⟨r,s,hr,rs,hs⟩ | ⟨r,s,hr,rs,hs⟩ | ⟨r,s,hr,rs,hs⟩
  · have er : r.1 = p.1 := L.layout.hit_own hr
    have es : s.1 = q.1 := L.layout.near_own hs
    exact es ▸ K.closed (er.symm ▸ hp) rs
  · have er : r.1 = q.1 := L.layout.hit_own hr
    have es : s.1 = p.1 := L.layout.near_own hs
    exact er ▸ K.closed (es.symm ▸ hp) (L.link_rev rs)
  · have er : r.1 = p.1 := L.layout.hit_own hr
    exact False.elim ((K.quiet (p := r) (er.symm ▸ hp)).1 ⟨_,rs⟩)

theorem spread (hx : K.area x) (hy : (A.ring k).On y) (close : G.Close x y) :
    K.area y := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨i,rfl⟩ := hy
  exact K.from_node (p := ⟨k,i⟩) (K.isolate (q := ⟨k,i⟩) hp close)

theorem boundary (h : K.ofIndex p.1) (i : G.I (A.node p) e) (no : ¬G.Interior K.area e) :
    e = (A.ring p.1).spoke p.2 :=
  (A.ring p.1).out_edge _ i (fun m => no (K.interior h m))

theorem common (pt : A.Prepared T) : G.Common K.area T.f := by
  rintro x e ⟨p,h,rfl⟩ i no
  rw [K.boundary h i no,(pt.runs _).spoke_color,K.hue h]

theorem site : G.Site K.area := by
  constructor
  · rintro x ⟨p,h,rfl⟩
    refine ⟨(A.on_arm p).not_leaf,?_⟩
    rintro ⟨z,adj,leaf⟩
    rcases A.neighbors p adj with rfl|rfl|rfl
    · exact (A.on_arm _).not_leaf leaf
    · exact (A.on_arm _).not_leaf leaf
    · exact (K.quiet (p := p) h).2 leaf
  · rintro x e d ⟨p,h,rfl⟩ i j he hd
    exact (K.boundary h i he).trans (K.boundary h j hd).symm
  · rintro x y z ⟨p,h,rfl⟩ ⟨q,t,rfl⟩ no a b
    have arm : ∀ s : A.Slot, K.ofIndex s.1 → G.Adj (A.node s) z → z = A.out s := by
      intro s hs hsz
      rcases A.neighbors s hsz with rfl|rfl|rfl
      · exact False.elim (no (K.from_node (p := A.prev s) hs))
      · exact False.elim (no (K.from_node (p := A.next s) hs))
      · rfl
    apply Classical.byContradiction
    exact fun ne => (K.quiet (p := p) h).1 ⟨q,ne,(arm p h a).symm.trans (arm q t b)⟩

end Duo

theorem Long.duo (L : A.Long) (hi : A.High) (h : L.layout.SetAside k) :
    ∃ K : Duo L, K.ofIndex k := by
  obtain ⟨a,l,h,b⟩ := h
  exact ⟨⟨hi,k,l,a,b,h⟩,.inl rfl⟩

end Network.Net.Family
end

/- 64. Network/Number.lean -/
section
/-! Index a cycle starting from any specified link. -/
namespace Network
open Selection

theorem Wheel.shift (w : Wheel) (i : w.Pos) (k : Nat) (hk : k < w.n) :
    (walk w.next k i).val =
      if i.val+k < w.n then i.val+k else i.val+k-w.n := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,w.next_val,ih (by omega)]
    split <;> split <;> split <;> omega

theorem Wheel.shifts_inj (w : Wheel) (i : w.Pos) {k j : Nat} (hk : k < w.n) (hj : j < w.n)
    (eq : walk w.next k i = walk w.next j i) : k = j := by
  have e := congrArg Fin.val eq
  rw [w.shift i k hk,w.shift i j hj] at e
  split at e <;> split at e <;> omega

namespace Net.Family
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}

structure Index (A : Family S) (k : C) where
  origin : (A.ring k).Pos

variable {k : C} {p : A.Slot} {i j : Nat}
namespace Index
variable (F : A.Index k)

def slot (i : Nat) : A.Slot := ⟨k,walk (A.ring k).next i F.origin⟩

@[simp] theorem own (i : Nat) : (F.slot i).1 = k := rfl
@[simp] theorem succ (i : Nat) : F.slot (i+1) = A.next (F.slot i) := rfl

theorem period (i : Nat) : F.slot ((A.ring k).n+i) = F.slot i := by
  unfold slot
  rw [walk_add,(A.ring k).period]

theorem reduce (i : Nat) : F.slot (i % (A.ring k).n) = F.slot i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hn := (A.ring k).size
    by_cases lt : i < (A.ring k).n
    · rw [Nat.mod_eq_of_lt lt]
    · rw [Nat.mod_eq_sub_mod (by omega),ih _ (by omega)]
      exact (F.period (i-(A.ring k).n)).symm.trans
        (congrArg F.slot (show (A.ring k).n+(i-(A.ring k).n) = i by omega))

theorem inj (hi : i < (A.ring k).n) (hj : j < (A.ring k).n)
    (eq : F.slot i = F.slot j) : i = j :=
  (A.ring k).shifts_inj F.origin hi hj (eq_of_heq (Sigma.mk.inj eq).2)

theorem all (hp : p.1 = k) : ∃ i, i < (A.ring k).n ∧ F.slot i = p := by
  obtain ⟨l,u⟩ := p
  change l = k at hp
  subst l
  obtain ⟨i,hi⟩ := (A.ring k).orbit F.origin u
  refine ⟨i % (A.ring k).n,Nat.mod_lt _ (by have := (A.ring k).size; omega),?_⟩
  rw [F.reduce]
  exact congrArg (Sigma.mk k) hi

theorem side (i : Nat) : (A.ring k).Side (A.node (F.slot i))
    (A.node (F.slot ((i+1)%(A.ring k).n))) := by
  rw [F.reduce]
  exact A.on_side _

theorem successor (hj : j < (A.ring k).n)
    (eq : A.next (F.slot i) = F.slot j) : j = (i+1)%(A.ring k).n := by
  refine F.inj hj (Nat.mod_lt _ (by omega)) ?_
  rw [F.reduce,←eq,F.succ]

end Index

/-- Numbering only needs the two rings, their types and their link
targets. The same local test applies to non-dense pairs at a root. -/
structure Panel (L : A.Long) where
  high : A.High
  a : C
  b : C
  ne : a ≠ b
  long_left : 5 ≤ (A.ring a).n
  long_right : 5 ≤ (A.ring b).n
  target : ∀ {p q : A.Slot}, p.1 = a → L.layout.link p q → q.1 = b
  back : ∀ {p q : A.Slot}, p.1 = b → L.layout.link p q → q.1 = a
  hue : ∀ {k : C}, k = a ∨ k = b → A.hue k = Hue.X
  clear : ∀ {p : A.Slot}, p.1 = a ∨ p.1 = b → ¬L.layout.mark p

namespace Panel
variable (K : Panel L) {x y z : V} {e : E} {T : G.State C}

def ofIndex (k : C) := k = K.a ∨ k = K.b
def area (x : V) := ∃ p : A.Slot, K.ofIndex p.1 ∧ A.node p = x

theorem first : K.ofIndex K.a := .inl rfl
theorem second : K.ofIndex K.b := .inr rfl

theorem from_node (h : K.ofIndex p.1) : K.area (A.node p) := ⟨_,h,rfl⟩
theorem index (h : K.area (A.node p)) : K.ofIndex p.1 := by
  obtain ⟨q,t,eq⟩ := h
  exact A.node_inj eq ▸ t

theorem from_on (h : K.ofIndex k) (m : (A.ring k).On x) : K.area x := by
  obtain ⟨i,rfl⟩ := m
  exact ⟨⟨k,i⟩,h,rfl⟩

theorem interior (h : K.ofIndex k) (m : (A.ring k).Has e) : G.Interior K.area e :=
  fun _ ix => K.from_on h ((A.ring k).has_on m ix)

theorem boundary (h : K.ofIndex p.1) (i : G.I (A.node p) e) (no : ¬G.Interior K.area e) :
    e = (A.ring p.1).spoke p.2 :=
  (A.ring p.1).out_edge _ i (fun m => no (K.interior h m))

theorem common (pt : A.Prepared T) : G.Common K.area T.f := by
  rintro x e ⟨p,h,rfl⟩ i no
  rw [K.boundary h i no,(pt.runs _).spoke_color,K.hue h]

theorem site : G.Site K.area := by
  constructor
  · rintro x ⟨p,h,rfl⟩
    refine ⟨(A.on_arm p).not_leaf,?_⟩
    rintro ⟨z,adj,leaf⟩
    rcases A.neighbors p adj with rfl|rfl|rfl
    · exact (A.on_arm _).not_leaf leaf
    · exact (A.on_arm _).not_leaf leaf
    · exact K.clear h leaf
  · rintro x e d ⟨p,h,rfl⟩ i j he hd
    exact (K.boundary h i he).trans (K.boundary h j hd).symm
  · rintro x y z ⟨p,h,rfl⟩ ⟨q,t,rfl⟩ no a b
    have arm : ∀ s : A.Slot, K.ofIndex s.1 → G.Adj (A.node s) z → z = A.out s := by
      intro s hs hsz
      rcases A.neighbors s hsz with rfl|rfl|rfl
      · exact False.elim (no (K.from_node (p := A.prev s) hs))
      · exact False.elim (no (K.from_node (p := A.next s) hs))
      · rfl
    apply Classical.byContradiction
    intro ne
    have nh := A.diff_type (A.on_arm p)
      (show (A.ring q.1).Arm (A.node q) (A.out p) from by
        rw [←arm p h a,arm q t b]
        exact A.on_arm q) ne
    exact nh ((K.hue h).trans (K.hue t).symm)

structure Numbering where
  I : A.Index K.a
  J : A.Index K.b

end Panel

namespace Duo
variable (K : Duo L)

abbrev n := (A.ring K.a).n
abbrev m := (A.ring K.b).n

def panel : Panel L :=
  ⟨K.high,K.a,K.b,K.ne,K.long_left,K.swap.long_left,K.target,K.swap.target,
    fun h => K.hue h,fun {p} h => (K.quiet (p := p) h).2⟩

theorem numbered : ∃ F : K.panel.Numbering, L.layout.link (F.I.slot 0) (F.J.slot 0) := by
  obtain ⟨⟨a,i⟩,⟨b,j⟩,ha,hb,h⟩ := K.part
  change a = K.a at ha
  change b = K.b at hb
  subst a b
  exact ⟨⟨⟨i⟩,⟨j⟩⟩,h⟩

end Duo
end Net.Family
end Network
end

/- 65. Network/Word.lean -/
section
/-! A word from a pair of linked rings. -/
namespace Network.Net.Family.Panel
open Packing.Dense
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  (K : Panel L)

abbrev n := (A.ring K.a).n
abbrev m := (A.ring K.b).n

theorem n5 : 5 ≤ K.n := K.long_left
theorem m5 : 5 ≤ K.m := K.long_right
theorem npos : 0 < K.n := Nat.lt_of_lt_of_le (by decide) K.n5
theorem mpos : 0 < K.m := Nat.lt_of_lt_of_le (by decide) K.m5

namespace Numbering
variable {K} (F : K.Numbering) {i j k : Nat}

def linked (i j : Nat) := L.layout.link (F.I.slot i) (F.J.slot j)

noncomputable def code (i : Nat) : Nat := by
  classical
  exact if h : ∃ j, j < K.m ∧ F.linked i j then Classical.choose h + 1 else 0

noncomputable def word : Word := (List.range K.n).map F.code

@[simp] theorem length : F.word.length = K.n := by simp [word]

theorem wrap (i : Nat) : F.code (K.n + i) = F.code i := by
  classical
  have h : F.linked (K.n+i) = F.linked i := by
    funext j
    unfold linked
    rw [F.I.period]
  unfold code
  simp only [h]

theorem read (h : F.code i ≠ 0) :
    ∃ j, j < K.m ∧ F.linked i j ∧ F.code i = j+1 := by
  classical
  have yes : ∃ j, j < K.m ∧ F.linked i j :=
    Classical.byContradiction (fun no => h (dif_neg no))
  obtain ⟨b,k⟩ := Classical.choose_spec yes
  exact ⟨_,b,k,dif_pos yes⟩

theorem write (hj : j < K.m) (h : F.linked i j) : F.code i = j+1 := by
  classical
  have yes : ∃ j, j < K.m ∧ F.linked i j := ⟨_,hj,h⟩
  obtain ⟨b,k⟩ := Classical.choose_spec yes
  have eq := F.J.inj b hj ((L.rules K.high).link_fun k h)
  exact (dif_pos yes).trans (congrArg (·+1) eq)

theorem value (_hj : j < K.m) (h : F.code i = j+1) : F.linked i j := by
  obtain ⟨k,_,link,eq⟩ := F.read (show F.code i ≠ 0 by omega)
  have same : k = j := by omega
  exact same ▸ link

theorem nonzero (h : L.layout.Linked (F.I.slot i)) : F.code i ≠ 0 := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨j,hj,rfl⟩ := F.J.all (K.target (p := F.I.slot i) rfl hq)
  rw [F.write hj hq]
  omega

theorem used (h : L.layout.Linked (F.J.slot j)) (hj : j < K.m) :
    ∃ i, i < K.n ∧ F.code i = j+1 := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨i,hi,rfl⟩ := F.I.all (K.back (p := F.J.slot j) rfl hq)
  exact ⟨i,hi,F.write hj (L.link_rev hq)⟩

theorem dense (hd : L.layout.Dense K.b) (j : Nat) (hj : j < K.m) :
    ∃ i, i < K.n ∧ (F.code i = j+1 ∨ F.code i = ((j+1)%K.m)+1) := by
  rcases hd (F.J.slot j) rfl with h|h
  · obtain ⟨i,hi,eq⟩ := F.used h hj
    exact ⟨i,hi,.inl eq⟩
  · have next : L.layout.Linked (F.J.slot ((j+1)%K.m)) := by rw [F.J.reduce]; exact h
    obtain ⟨i,hi,eq⟩ := F.used next (Nat.mod_lt _ K.mpos)
    exact ⟨i,hi,.inr eq⟩

theorem unique (hi : i < K.n) (hj : j < K.n) (h : F.code i ≠ 0)
    (eq : F.code i = F.code j) : i = j := by
  obtain ⟨l,hl,a,v⟩ := F.read h
  have b := F.value hl (eq.symm.trans v)
  exact F.I.inj hi hj ((L.rules K.high).link_fun (L.link_rev a) (L.link_rev b))

theorem pair (h : F.linked i j) (t : F.linked (i+1) k) :
    j ≠ k ∧ k ≠ (j+1)%K.m ∧ j ≠ (k+1)%K.m := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    have eq := (L.rules K.high).link_fun (L.link_rev t) (L.link_rev h)
    exact L.layout.len1 (F.I.slot i) eq
  · rintro rfl
    exact no_square K.ne (L.link_arm h) (L.link_arm t) (A.on_side _) (F.J.side j)
  · rintro rfl
    exact no_square K.ne (L.link_arm h) (L.link_arm t) (A.on_side _) (F.J.side k).rev

theorem join (i : Nat) (cover : L.layout.Linked (F.I.slot i) ∨ L.layout.Linked (F.I.slot (i+1))) : allowed K.m (F.code (i+1)) (F.code i) = true := by
  by_cases hi : F.code i = 0
  · have hj := F.nonzero (i := i+1) (cover.resolve_left (fun h => F.nonzero h hi))
    simp [allowed,hi,show F.code (i+1) ≠ 0 from hj]
  by_cases ht : F.code (i+1) = 0
  · simp [allowed,ht,Ne.symm hi]
  obtain ⟨j,hj,e,eq⟩ := F.read hi
  obtain ⟨k,hk,t,et⟩ := F.read ht
  obtain ⟨ne,jk,kj⟩ := F.pair e t
  have fwd : j+1 ≠ k := by
    intro h
    rw [h,Nat.mod_eq_of_lt hk] at jk
    contradiction
  have rev : k+1 ≠ j := by
    intro h
    rw [h,Nat.mod_eq_of_lt hj] at kj
    contradiction
  have end1 : j+1 = K.m → k ≠ 0 := by
    intro h
    rwa [h,Nat.mod_self] at jk
  have end2 : k+1 = K.m → j ≠ 0 := by
    intro h
    rwa [h,Nat.mod_self] at kj
  simp [allowed,eq,et]
  omega

theorem bound (i : Nat) : F.code i ≤ K.m := by
  by_cases h : F.code i = 0
  · omega
  obtain ⟨j,hj,_,eq⟩ := F.read h
  omega

theorem start (link : F.linked 0 0) : F.code 0 = 1 := F.write K.mpos link

end Numbering
end Network.Net.Family.Panel
end

/- 66. Network/Free.lean -/
section
/-! If two arcs are compatible, rotations give a patch. The two
original defects also pay for a local change in the other cases. -/
namespace Network.Net.Family.Duo
variable {V E C : Type} {G : Net V E} {S T : G.State C} {A : Family S}
    {L : A.Long} (K : Duo L) {e : E} {k : C}

def Free := ∃ p q : A.Slot, p.1 = K.a ∧ q.1 = K.b ∧ ¬L.layout.Conflict p q

theorem reversed (h : K.swap.Free) : K.Free := by
  obtain ⟨p,q,hp,hq,ok⟩ := h
  exact ⟨q,p,hq,hp,fun c => ok (L.layout.conflict_sym (L.rules K.high) c)⟩

theorem paid (M : Catalog E) (mf : G.Minimum M S.f) : G.Paid M K.area S.f := by
  obtain ⟨x,_,j⟩ := S.ends (S.uncolored K.a)
  exact ⟨⟨mf,K.common A.initial,S.hole K.a,S.hole K.b,fun eq => K.ne (S.injective eq),
    K.interior K.first (A.runs _).has,K.interior K.second (A.runs _).has,
    S.uncolored _,S.uncolored _,x,j.left⟩⟩

theorem only (pt : A.Prepared T) (h : G.Interior K.area (T.hole k)) : K.ofIndex k := by
  obtain ⟨i,eq⟩ := (pt.runs k).has
  rw [←eq] at h
  exact K.index (p := ⟨k,i⟩) (h _ ((A.ring k).join i).left)

theorem free_solution (op : K.Free) :
    ∃ T : G.State C, A.Prepared T ∧ G.Far (T.hole K.a) (T.hole K.b) := by
  obtain ⟨⟨u,i⟩,⟨v,j⟩,x,y,ok⟩ := op
  change u = K.a at x
  change v = K.b at y
  subst u v
  obtain ⟨U,pu,ha,_⟩ := A.initial.rotate K.a i
  obtain ⟨T,pt,hb,rest,_⟩ := pu.rotate K.b j
  refine ⟨T,pt,?_⟩
  rw [rest _ K.ne,ha,hb]
  exact L.far (s := ⟨K.a,i⟩) (t := ⟨K.b,j⟩) K.ne ok

theorem patchable (op : K.Free) : G.Patchable K.area := by
  classical
  obtain ⟨T,pt,far⟩ := K.free_solution op
  intro f common
  let h := fun e => if G.Interior K.area e then T.f e else f e
  have same : ∀ ⦃x e⦄, K.area x → G.I x e → h e = T.f e := by
    intro x e hx i
    unfold h
    split
    · rfl
    next no => exact (common hx i no).trans (K.common pt hx i no).symm
  have blank : ∀ ⦃e⦄, G.Interior K.area e → h e = none → e = T.hole K.a ∨ e = T.hole K.b := by
    intro e t he
    have m : T.f e = none := by simpa [h,t] using he
    obtain ⟨k,rfl⟩ := T.covers e m
    exact (K.only pt t).imp (congrArg T.hole) (congrArg T.hole)
  refine ⟨h,fun _ no => if_neg no,?_,⟨[T.hole K.a,T.hole K.b],Nat.le_refl _,?_⟩,
    fun _ t _ _ i => K.site.good (t _ i),?_⟩
  · intro x hx e d a i j he hd
    rw [same hx i] at he
    rw [same hx j] at hd
    exact T.proper i j he hd
  · intro e t he
    simpa using blank t he
  · intro e d te he td hd ne
    rcases blank te he with rfl|rfl <;> rcases blank td hd with rfl|rfl
    · contradiction
    · exact far
    · exact far.rev
    · contradiction

end Network.Net.Family.Duo
end

/- 67. Network/Limit.lean -/
section
/-! At most twelve arcs of a partner are blocked by one arc. -/
namespace Network.Net.Family

variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {p q s t : A.Slot}

namespace Long
variable (L : A.Long)

noncomputable def mate (s : A.Slot) : A.Slot := by
  classical exact if h : L.layout.Linked s then Classical.choose h else s

theorem mate_eq (h : L.layout.link p q) : L.mate p = q := by
  have hp : L.layout.Linked p := ⟨q,h⟩
  have he : L.mate p = Classical.choose hp := by
    unfold mate
    exact dif_pos hp
  rw [he]
  exact A.node_inj ((Classical.choose_spec hp).2.symm.trans h.2)

def around (A : Family S) (p : A.Slot) :=
  [p,A.prev p,A.next p,A.prev (A.prev p)]
def touching (A : Family S) (p : A.Slot) := [p,A.prev p]

theorem around_mem (h : L.layout.Near s p) : s ∈ around A p := by
  change (p = s ∨ p = A.next s) ∨ p = A.prev s ∨ p = A.next (A.next s) at h
  rcases h with (rfl|rfl)|rfl|rfl <;> simp [around]

theorem touching_mem (h : L.layout.Hit s p) : s ∈ touching A p := by
  change p = s ∨ p = A.next s at h
  rcases h with rfl|rfl <;> simp [touching]

noncomputable def list12 (s : A.Slot) :=
  (around A (L.mate s) ++ around A (L.mate (A.next s))) ++
  (touching A (L.mate (A.prev s)) ++ touching A (L.mate (A.next (A.next s))))

theorem center_mem (h : L.layout.Hit s p) (link : L.layout.link p q)
    (adj : L.layout.Near t q) : t ∈ L.list12 s := by
  have ht : t ∈ around A (L.mate p) := by rw [L.mate_eq link]; exact L.around_mem adj
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  rcases h with rfl|rfl
  · exact .inl ht
  · exact .inr ht

theorem outer_mem (h : L.layout.Near s p) (link : L.layout.link p q)
    (adj : L.layout.Hit t q) : t ∈ L.list12 s := by
  have ht : t ∈ touching A (L.mate p) := by rw [L.mate_eq link]; exact L.touching_mem adj
  rcases h with i|i|i
  · exact L.center_mem i link (.inl adj)
  · subst p; exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl ht)))
  · subst p; exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr ht)))

end Long
namespace Duo
variable (K : Duo L)

theorem blocked (h : ¬K.Free) (hs : s.1 = K.a) (ht : t.1 = K.b) : L.layout.Conflict s t :=
  Classical.byContradiction fun no => h ⟨_,_,hs,ht,no⟩

theorem limit (h : ¬K.Free) : (A.ring K.b).n ≤ 12 := by
  let s : A.Slot := ⟨K.a,(A.ring K.a).first⟩
  let R := A.ring K.b
  let f := fun i : R.Pos => (⟨K.b,i⟩ : A.Slot)
  have inj : Function.Injective f := fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2
  let l := (Catalog.fin R.n).all.map f
  have nd : l.Nodup :=
    List.Pairwise.map f (fun _ _ h eq => h (inj eq)) (Catalog.fin R.n).nodup
  have sub : l ⊆ L.list12 s := by
    intro t m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rcases K.blocked (s := s) (t := f i) h rfl rfl with
      ⟨p,q,hp,pq,hq⟩ | ⟨p,q,hp,pq,hq⟩ | ⟨p,q,hp,pq,hq⟩
    · exact L.center_mem hp pq hq
    · exact L.outer_mem hq (L.link_rev pq) hp
    · have he : p.1 = K.a := L.layout.hit_own hp
      exact False.elim ((K.quiet (p := p) (.inl he)).1 ⟨_,pq⟩)
  have len : l.length = (A.ring K.b).n := by simp [l,Catalog.fin,R]
  rw [←len]
  exact (Lists.size nd sub).1

theorem size (h : ¬K.Free) (order : (A.ring K.a).n ≤ (A.ring K.b).n) :
    ((A.ring K.a).n,(A.ring K.b).n) ∈ Packing.Dense.sizes := by
  have ha := K.long_left
  obtain ⟨u,hu⟩ := (A.ring K.a).odd
  obtain ⟨v,hv⟩ := (A.ring K.b).odd
  have hb := K.limit h
  simp only [Packing.Dense.sizes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

end Duo
end Network.Net.Family
end

/- 68. Packing/Mask.lean -/
section
/-! The bits used by the search have the expected edge-index meanings. -/
namespace Packing.Dense
variable {a b c d t m j : Nat}

theorem inc_bit (m k j : Nat) :
    (incident m (k+1)).testBit j = true ↔ k = j ∨ (k+m-1)%m = j := by
  have h : k+1+m-2 = k+m-1 := by omega
  simp [incident,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,h]

theorem near_bit (m k j : Nat) : (nearby m (k+1)).testBit j = true ↔
    (k = j ∨ (k+m-1)%m = j) ∨ (k+1)%m = j ∨ (k+m-2)%m = j := by
  have h : k+1+m-3 = k+m-2 := by omega
  simp [nearby,Nat.shiftLeft_eq,Nat.testBit_or,Nat.testBit_two_pow,h,inc_bit,or_assoc]

theorem inc_bounded (hm : 0 < m) (h : t ≤ m) (b : (incident m t).testBit j = true) : j < m := by
  cases t with
  | zero => simp [incident] at b
  | succ k =>
    rcases (inc_bit _ _ _).mp b with rfl|rfl
    · omega
    · exact Nat.mod_lt _ hm

theorem near_bounded (hm : 0 < m) (h : t ≤ m) (b : (nearby m t).testBit j = true) : j < m := by
  cases t with
  | zero => simp [nearby] at b
  | succ k =>
    rcases (near_bit _ _ _).mp b with l|rfl|rfl
    · exact inc_bounded hm h ((inc_bit _ _ _).mpr l)
    · exact Nat.mod_lt _ hm
    · exact Nat.mod_lt _ hm

theorem hit_bit (hm : 5 ≤ m) (hj : j < m) (h : t = j ∨ t = (j+1)%m) :
    (incident m (t+1)).testBit j = true := by
  apply (inc_bit _ _ _).mpr
  rcases h with rfl|rfl
  · exact .inl rfl
  right
  rw [show (j+1)%m + m - 1 = (j+1)%m + (m-1) by omega,Nat.mod_add_mod,
    show j+1+(m-1)=j+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]

theorem neighborhood_bit (hm : 5 ≤ m) (hj : j < m)
    (h : (t = j ∨ t = (j+1)%m) ∨ t = (j+m-1)%m ∨ t = (j+2)%m) :
    (nearby m (t+1)).testBit j = true := by
  apply (near_bit _ _ _).mpr
  rcases h with l|rfl|rfl
  · exact .inl ((inc_bit _ _ _).mp (hit_bit hm hj l))
  · right; left
    rw [Nat.mod_add_mod,show j+m-1+1=j+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
  · right; right
    rw [show (j+2)%m + m - 2 = (j+2)%m + (m-2) by omega,Nat.mod_add_mod,
      show j+2+(m-2)=j+m by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hj]

theorem full_window (hm : 5 ≤ m) (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (cover : ∀ j, j < m →
      (incident m a).testBit j = true ∨ (nearby m b).testBit j = true ∨
      (nearby m c).testBit j = true ∨ (incident m d).testBit j = true) :
    blocked m a b c d = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro j
  have pos : 0 < m := by omega
  simp only [Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
  by_cases hj : j < m
  · simp only [decide_eq_true hj,Bool.or_eq_true,or_assoc]
    exact cover j hj
  rw [decide_eq_false hj]
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [Bool.or_eq_true,or_assoc] at bad
  rcases bad with i|i|i|i
  · exact hj (inc_bounded pos ha i)
  · exact hj (near_bounded pos hb i)
  · exact hj (near_bounded pos hc i)
  · exact hj (inc_bounded pos hd i)

end Packing.Dense
end

/- 69. Network/Window.lean -/
section
/-! Every pair without compatible arcs yields an accepted word.
The bit tests represent the two directions of link interference. -/
namespace Network.Net.Family.Panel.Numbering
open Packing.Dense
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {K : Panel L} (F : K.Numbering) {i j : Nat} {p : A.Slot}

theorem hit (hj : j < K.m) (h : L.layout.Hit (F.J.slot j) p) :
    ∃ t, t < K.m ∧ p = F.J.slot t ∧ (t = j ∨ t = (j+1)%K.m) := by
  rcases h with rfl|rfl
  · exact ⟨j,hj,rfl,.inl rfl⟩
  · exact ⟨_,Nat.mod_lt _ K.mpos,(F.J.reduce (j+1)).symm,.inr rfl⟩

theorem near (hj : j < K.m) (h : L.layout.Near (F.J.slot j) p) :
    ∃ t, t < K.m ∧ p = F.J.slot t ∧
      ((t = j ∨ t = (j+1)%K.m) ∨ t = (j+K.m-1)%K.m ∨ t = (j+2)%K.m) := by
  rcases h with h|h|h
  · obtain ⟨t,ht,eq,r⟩ := F.hit hj h
    exact ⟨_,ht,eq,.inl r⟩
  · refine ⟨_,Nat.mod_lt _ K.mpos,?_,.inr (.inl rfl)⟩
    rw [F.J.reduce,h]
    apply L.layout.next_inj
    rw [L.layout.np]
    change F.J.slot j = F.J.slot (j+K.m-1+1)
    rw [show j+K.m-1+1=K.m+j by omega,F.J.period]
  · refine ⟨_,Nat.mod_lt _ K.mpos,?_,.inr (.inr rfl)⟩
    rw [F.J.reduce,h]
    rfl

theorem hit_inc (hj : j < K.m) (h : L.layout.Hit (F.J.slot j) p)
    (a : L.layout.link (F.I.slot i) p) :
    (incident K.m (F.code i)).testBit j = true := by
  obtain ⟨t,ht,rfl,v⟩ := F.hit hj h
  rw [F.write ht a]
  exact hit_bit K.m5 hj v

theorem near_inc (hj : j < K.m) (h : L.layout.Near (F.J.slot j) p)
    (a : L.layout.link (F.I.slot i) p) :
    (nearby K.m (F.code i)).testBit j = true := by
  obtain ⟨t,ht,rfl,v⟩ := F.near hj h
  rw [F.write ht a]
  exact neighborhood_bit K.m5 hj v

theorem window (i : Nat) (stuck : ∀ j, L.layout.Conflict (F.I.slot (i+1)) (F.J.slot j)) :
    Packing.Dense.blocked K.m (F.code (i+3)) (F.code (i+2)) (F.code (i+1)) (F.code i) = true := by
  apply full_window K.m5 (F.bound _) (F.bound _) (F.bound _) (F.bound _)
  intro j hj
  rcases stuck j with
    ⟨p,q,hp,link,hq⟩ | ⟨q,p,hq,link,hp⟩ | ⟨p,q,hp,meet,hq⟩
  · rcases hp with rfl|rfl
    · exact .inr (.inr (.inl (F.near_inc (i := i+1) hj hq link)))
    · exact .inr (.inl (F.near_inc (i := i+2) hj hq link))
  · have l := L.link_rev link
    rcases hp with (rfl|rfl)|rfl|rfl
    · exact .inr (.inr (.inl (F.near_inc (i := i+1) hj (.inl hq) l)))
    · exact .inr (.inl (F.near_inc (i := i+2) hj (.inl hq) l))
    · change L.layout.link (A.prev (A.next (F.I.slot i))) q at l
      rw [A.pn] at l
      exact .inr (.inr (.inr (F.hit_inc hj hq l)))
    · exact .inl (F.hit_inc (i := i+3) hj hq l)
  · have he : p.1 = K.a := L.layout.hit_own hp
    have hf : q.1 = K.b := L.layout.hit_own hq
    apply False.elim
    apply (L.rules K.high).meet_diff meet
    change (A.hue p.1).rank = (A.hue q.1).rank
    rw [K.hue (.inl he),K.hue (.inr hf)]

section
variable {D : Duo L} (H : D.panel.Numbering)

theorem sequence (anchor : H.linked 0 0) (stuck : ¬D.Free) : Sequence D.n D.m H.code :=
  ⟨D.panel.n5,H.start anchor,H.wrap,H.bound,fun _ _ => H.unique,
    fun i => H.join i (D.left (H.I.slot i) rfl),
    fun i => H.window i (fun _ => D.blocked stuck rfl rfl),H.dense D.right⟩

theorem accepted (anchor : H.linked 0 0) (stuck : ¬D.Free) :
    Extends D.m (H.word.length-1) [1] H.word.reverse := by
  rw [H.length]
  exact (H.sequence anchor stuck).accepted
end

#print axioms accepted
end Network.Net.Family.Panel.Numbering
end

/- 70. Network/Polygon.lean -/
section
/-! Interpret the graph built from two polygons, a word of links and a
matching of same-side chords. -/
namespace Packing.Local
open Packing.Dense

variable {i j k n m s : Nat} {w : Word} {e d : Edge} {l : Graph}

theorem polygon_iff :
    e ∈ polygon n s ↔ ∃ i, i < n ∧ e = edge (s+i) (s+(i+1)%n) := by
  simp only [polygon,List.mem_map,List.mem_range]
  exact ⟨fun ⟨i,h,eq⟩ => ⟨i,h,eq.symm⟩,fun ⟨i,h,eq⟩ => ⟨i,h,eq.symm⟩⟩

theorem base_iff :
    e ∈ base m w ↔ (∃ i, i < w.length ∧ e = edge i ((i+1)%w.length)) ∨
      (∃ i, i < m ∧ e = edge (w.length+i) (w.length+(i+1)%m)) ∨
      (∃ i k, i < w.length ∧ w[i]? = some (k+1) ∧ e = edge i (w.length+k)) := by
  simp only [base,List.mem_append,polygon_iff,Nat.zero_add,or_assoc]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨t,i⟩,h,r⟩
    have eq : w[i]? = some t := List.mem_zipIdx_iff_getElem?.mp h
    have hi : i < w.length := (List.getElem?_eq_some_iff.mp eq).choose
    cases t with
    | zero => simp at r
    | succ k =>
      have he : (i,w.length+k) = e := by
        simpa [show w.length+(k+1)-1=w.length+k by omega] using r
      exact ⟨i,k,hi,eq,by rw [edge,if_pos (by omega),he]⟩
  · rintro ⟨i,k,hi,r,rfl⟩
    exact ⟨(k+1,i),List.mem_zipIdx_iff_getElem?.mpr r,
      by simp [edge,show i ≤ w.length+k by omega,show w.length+(k+1)-1=w.length+k by omega]⟩

theorem candidate_iff :
    e ∈ allowedChords m w ↔
      (e.1 < w.length + m ∧ loose w e.1 = true) ∧ (e.2 < w.length + m ∧ loose w e.2 = true) ∧
        e.1 < e.2 ∧ (e.1 < w.length ↔ e.2 < w.length) := by
  obtain ⟨a,b⟩ := e
  simp only [allowedChords,candidates,List.mem_flatMap,List.mem_filterMap,
    List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨i,hi,j,hj,ok⟩
    split at ok
    next h =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact ⟨hi,hj,h⟩
    next => contradiction
  · rintro ⟨ha,hb,h⟩
    exact ⟨a,ha,b,hb,if_pos h⟩

theorem apart_edges (h : ∀ i ∈ ends e, i ∈ ends d → False) : disjoint e d = true := by
  have left : touches d e.1 ≠ true := fun ht =>
    h _ (mem_ends.mpr (.inl rfl)) (touched.mp ht)
  have right : touches d e.2 ≠ true := fun ht =>
    h _ (mem_ends.mpr (.inr rfl)) (touched.mp ht)
  rw [disjoint,Bool.not_eq_true']
  exact Bool.or_eq_false_iff.mpr ⟨Bool.eq_false_iff.mpr left,Bool.eq_false_iff.mpr right⟩

/-- The predicate selects some candidates that are pairwise disjoint.
Duplicate candidates, if present, can be skipped. -/
theorem all_matchings (P : Edge → Prop)
    (apart : ∀ e d, P e → P d → e ≠ d → disjoint e d = true) (l : Graph) :
    ∃ ch ∈ matchings l, ∀ e, e ∈ ch ↔ e ∈ l ∧ P e := by
  induction l with
  | nil => exact ⟨[],by simp [matchings],by simp⟩
  | cons e l ih =>
    obtain ⟨ch,mem,all⟩ := ih
    rw [matchings]
    by_cases skip : ¬P e ∨ e ∈ ch
    · refine ⟨ch,List.mem_append.mpr (.inl mem),?_⟩
      intro t
      rw [all,List.mem_cons]
      have he := all e
      grind
    have pe := Classical.byContradiction (fun no => skip (.inl no))
    have new : e ∉ ch := fun h => skip (.inr h)
    refine ⟨e :: ch,List.mem_append.mpr (.inr ?_),?_⟩
    · refine List.mem_map.mpr ⟨ch,List.mem_filter.mpr ⟨mem,?_⟩,rfl⟩
      exact List.all_eq_true.mpr (fun d md => apart e d pe ((all d).mp md).2
        (fun eq => new (eq.symm ▸ md)))
    · intro t
      rw [List.mem_cons,all,List.mem_cons]
      grind

end Packing.Local
end

/- 71. Network/Labels.lean -/
section
/-! A single set of labels for both rings. -/
namespace Network.Net.Family.Panel.Numbering
open Packing.Local

variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {K : Panel L} (F : K.Numbering) {i j : Nat} {p : A.Slot}

def pos (i : Nat) : A.Slot := if i < K.n then F.I.slot i else F.J.slot (i-K.n)
def vertex (i : Nat) : V := A.node (F.pos i)

theorem left (hi : i < K.n) : F.pos i = F.I.slot i := if_pos hi
@[simp] theorem right (i : Nat) : F.pos (K.n+i) = F.J.slot i := by
  simp [pos,show ¬ K.n+i < K.n by omega]

theorem in_pair (i : Nat) : K.ofIndex (F.pos i).1 := by
  unfold pos
  split
  · exact K.first
  · exact K.second

theorem inside (i : Nat) : K.area (F.vertex i) := K.from_node (F.in_pair i)

theorem pos_inj (hi : i < K.n+K.m) (hj : j < K.n+K.m) (eq : F.pos i = F.pos j) : i = j := by
  unfold pos at eq
  split at eq <;> split at eq
  · exact F.I.inj (by assumption) (by assumption) eq
  · exact False.elim (K.ne (congrArg Sigma.fst eq))
  · exact False.elim (K.ne (congrArg Sigma.fst eq.symm))
  · have h := F.J.inj (i := i-K.n) (j := j-K.n)
      (show i-K.n < K.m by omega) (show j-K.n < K.m by omega) eq
    omega

theorem inj (hi : i < K.n+K.m) (hj : j < K.n+K.m) (eq : F.vertex i = F.vertex j) : i = j :=
  F.pos_inj hi hj (A.node_inj eq)

theorem onto (hp : K.ofIndex p.1) : ∃ i, i < K.n+K.m ∧ F.pos i = p := by
  rcases hp with h|h
  · obtain ⟨i,hi,rfl⟩ := F.I.all h
    exact ⟨_,Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _),F.left hi⟩
  · obtain ⟨i,hi,rfl⟩ := F.J.all h
    exact ⟨_,Nat.add_lt_add_left hi _,F.right _⟩

theorem cover {x : V} (h : K.area x) : ∃ i, i < K.n+K.m ∧ F.vertex i = x := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨i,hi,rfl⟩ := F.onto hp
  exact ⟨i,hi,rfl⟩

theorem eq_side (eq : (F.pos i).1 = (F.pos j).1) : i < K.n ↔ j < K.n := by
  unfold pos at eq
  have ne := K.ne
  split at eq <;> split at eq <;> simp only [Index.own] at eq <;> grind

theorem read_left (hi : i < K.n) : F.word[i]? = some (F.code i) := by
  simp [word,hi]

theorem slot_loose (hi : i < K.n+K.m) (h : ¬L.layout.Linked (F.pos i)) :
    loose F.word i = true := by
  unfold loose
  rw [F.length]
  split
  next hx =>
    rw [F.read_left hx]
    have zero : F.code i = 0 := by
      apply Classical.byContradiction
      intro no
      obtain ⟨j,_,link,_⟩ := F.read no
      rw [F.left hx] at h
      exact h ⟨_,link⟩
    simp [zero]
  next hx =>
    have hj : i-K.n < K.m := by omega
    have eq : F.pos i = F.J.slot (i-K.n) := if_neg hx
    rw [eq] at h
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨j,_,v⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
    rw [show i+1-K.n=i-K.n+1 by omega] at v
    exact h ⟨_,L.link_rev (F.value hj v)⟩

/-- A chord is a spoke whose two slots belong to the same ring. -/
def chord (i j : Nat) :=
  i < K.n+K.m ∧ j < K.n+K.m ∧ (F.pos i).1 = (F.pos j).1 ∧ A.out (F.pos i) = F.vertex j

def isChord (e : Edge) := e.1 < e.2 ∧ F.chord e.1 e.2

variable {F}

theorem chord.arm (h : F.chord i j) :
    (A.ring (F.pos i).1).Arm (F.vertex i) (F.vertex j) := by
  rw [←h.2.2.2]
  exact A.on_arm _

theorem chord.rev (h : F.chord i j) : F.chord j i :=
  ⟨h.2.1,h.1,h.2.2.1.symm,
    (A.on_arm _).unique (A.other_arm h.arm (A.on_node (F.pos j)))⟩

theorem chord.loose (h : F.chord i j) : Packing.Local.loose F.word i = true := by
  apply F.slot_loose h.1
  rintro ⟨q,l⟩
  have eq : F.pos j = q := A.node_inj (h.2.2.2.symm.trans l.2)
  exact l.1 (h.2.2.1.trans (congrArg Sigma.fst eq))

theorem chord.unique (h : F.chord i j) {k : Nat} (u : F.chord i k) : j = k :=
  F.inj h.2.1 u.2.1 (h.2.2.2.symm.trans u.2.2.2)

theorem chord.is_edge (h : F.chord i j) : F.isChord (edge i j) := by
  have ne : i ≠ j := fun eq => h.arm.ne (congrArg F.vertex eq)
  unfold edge
  split
  · exact ⟨show i < j by omega,h⟩
  · exact ⟨show j < i by omega,h.rev⟩

theorem isChord.allowed {e : Edge} (h : F.isChord e) : e ∈ allowedChords K.m F.word := by
  rw [candidate_iff,F.length]
  exact ⟨⟨h.2.1,h.2.loose⟩,⟨h.2.2.1,h.2.rev.loose⟩,h.1,F.eq_side h.2.2.2.1⟩

theorem isChord.at_end {e : Edge} (h : F.isChord e) (m : i ∈ Packing.Local.ends e) :
    ∃ j, F.chord i j ∧ e = edge i j := by
  have eq : e = edge e.1 e.2 := by rw [edge,if_pos (Nat.le_of_lt h.1)]
  rcases mem_ends.mp m with rfl|rfl
  · exact ⟨_,h.2,eq⟩
  · exact ⟨_,h.2.rev,eq.trans (edge_comm _ _)⟩

theorem isChord.apart {e d : Edge} (h : F.isChord e) (t : F.isChord d) (ne : e ≠ d) :
    disjoint e d = true := by
  apply apart_edges
  intro k a b
  obtain ⟨u,c,eq⟩ := h.at_end a
  obtain ⟨v,p,ed⟩ := t.at_end b
  rw [c.unique p] at eq
  exact ne (eq.trans ed.symm)

theorem chords (F : K.Numbering) :
    ∃ ch ∈ matchings (allowedChords K.m F.word), ∀ e, e ∈ ch ↔ F.isChord e := by
  obtain ⟨ch,m,h⟩ := all_matchings F.isChord (fun _ _ a b => a.apart b) (allowedChords K.m F.word)
  exact ⟨_,m,fun e => ⟨fun t => ((h e).mp t).2,fun t => (h e).mpr ⟨t.allowed,t⟩⟩⟩

end Network.Net.Family.Panel.Numbering
end

/- 72. Network/Shape.lean -/
section
/-! Recover exactly the induced graph, including chords, in the
numbering used by the kernel test. -/
namespace Network.Net.Family.Panel.Numbering
open Packing.Local

variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {K : Panel L} (F : K.Numbering) {i j : Nat} {e : Edge} {ch : Graph}

theorem pair_adj (h : G.Adj (F.vertex i) (F.vertex j)) :
    G.Adj (F.vertex (edge i j).1) (F.vertex (edge i j).2) := by
  rcases edge_cases i j with eq|eq <;> rw [eq]
  · exact h
  · exact h.rev

theorem plain_edge (h : e ∈ base K.m F.word) : G.Adj (F.vertex e.1) (F.vertex e.2) := by
  rw [base_iff,F.length] at h
  rcases h with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩|⟨u,v,hu,link,rfl⟩
  · apply F.pair_adj
    unfold vertex
    rw [F.left hu,F.left (Nat.mod_lt _ K.npos),F.I.reduce]
    exact ⟨_,A.join _⟩
  · apply F.pair_adj
    unfold vertex
    rw [F.right,F.right,F.J.reduce]
    exact ⟨_,A.join _⟩
  · apply F.pair_adj
    unfold vertex
    rw [F.left hu,F.right]
    rw [F.read_left hu] at link
    have eq := Option.some.inj link
    have hv : v < K.m := by have := F.bound u; omega
    exact (L.link_arm (F.value hv eq)).adj

theorem record_side (hi : i < K.n+K.m) (hj : j < K.n+K.m)
    (h : A.next (F.pos i) = F.pos j) : edge i j ∈ base K.m F.word := by
  rw [base_iff,F.length]
  by_cases a : i < K.n
  · have h1 := Nat.mod_lt (i+1) K.npos
    have v : j = (i+1)%K.n := by
      apply F.pos_inj hj (by omega)
      rw [←h,F.left a,F.left h1,F.I.reduce]
      rfl
    exact .inl ⟨_,a,by rw [v]⟩
  · have h1 := Nat.mod_lt (i-K.n+1) K.mpos
    have w : i = K.n+(i-K.n) := by omega
    have s : F.pos i = F.J.slot (i-K.n) := if_neg a
    have v : j = K.n+(i-K.n+1)%K.m := by
      apply F.pos_inj hj (by omega)
      rw [←h,s,F.right,F.J.reduce]
      rfl
    exact .inr (.inl ⟨i-K.n,by omega,congr (congrArg edge w) v⟩)

theorem record_forward (hi : i < K.n) (hj : j < K.n+K.m)
    (h : L.layout.link (F.pos i) (F.pos j)) : edge i j ∈ base K.m F.word := by
  have bj : ¬ j < K.n := by
    intro b
    rw [F.left hi,F.left b] at h
    exact h.1 rfl
  have s : F.pos j = F.J.slot (j-K.n) := if_neg bj
  rw [F.left hi,s] at h
  have eq := F.write (i := i) (j := j-K.n) (by omega) h
  rw [base_iff,F.length]
  exact .inr (.inr ⟨i,j-K.n,hi,by rw [F.read_left hi,eq],
    congrArg (edge i) (show j = K.n+(j-K.n) by omega)⟩)

theorem record_link (hi : i < K.n+K.m) (hj : j < K.n+K.m)
    (h : L.layout.link (F.pos i) (F.pos j)) : edge i j ∈ base K.m F.word := by
  by_cases bi : i < K.n
  · exact F.record_forward bi hj h
  have bj : j < K.n := by
    apply Classical.byContradiction
    intro no
    have s : F.pos i = F.J.slot (i-K.n) := if_neg bi
    have t : F.pos j = F.J.slot (j-K.n) := if_neg no
    rw [s,t] at h
    exact h.1 rfl
  rw [edge_comm]
  exact F.record_forward bj hi (L.link_rev h)

theorem record (cords : ∀ e, e ∈ ch ↔ F.isChord e)
    (hi : i < K.n+K.m) (hj : j < K.n+K.m)
    (a : G.Adj (F.vertex i) (F.vertex j)) : edge i j ∈ base K.m F.word ++ ch := by
  apply List.mem_append.mpr
  rcases A.neighbors (F.pos i) a with eq | eq | eq
  · have h := A.node_inj eq
    left
    rw [edge_comm]
    exact F.record_side hj hi (by rw [h,A.np])
  · exact .inl (F.record_side hi hj (A.node_inj eq).symm)
  · by_cases side : (F.pos i).1 = (F.pos j).1
    · have chord : F.chord i j := ⟨hi,hj,side,eq.symm⟩
      exact .inr ((cords _).mpr chord.is_edge)
    · exact .inl (F.record_link hi hj ⟨side,eq.symm⟩)

theorem faithful (cords : ∀ e, e ∈ ch ↔ F.isChord e)
    (h : edge i j ∈ base K.m F.word ++ ch) : G.Adj (F.vertex i) (F.vertex j) := by
  have a : G.Adj (F.vertex (edge i j).1) (F.vertex (edge i j).2) := by
    rcases List.mem_append.mp h with t|t
    · exact F.plain_edge t
    · exact ((cords _).mp t).2.arm.adj
  rcases edge_cases i j with eq|eq <;> rw [eq] at a
  · exact a
  · exact a.rev

theorem chart_with : ∃ ch ∈ matchings (allowedChords K.m F.word),
    ∃ D : G.Chart K.area (F.word.length+K.m) (base K.m F.word ++ ch), D.ExactEdges ∧ D.v = F.vertex ∧ (∀ e, e ∈ ch ↔ F.isChord e) := by
  obtain ⟨ch,h,cords⟩ := F.chords
  refine ⟨ch,h,?_⟩
  rw [F.length]
  let D : G.Chart K.area (K.n+K.m) (base K.m F.word ++ ch) :=
    ⟨K.site,F.vertex,fun _ _ => F.inj,fun i _ => F.inside i,
      fun _ => F.cover,fun _ _ => F.record cords⟩
  exact ⟨D,fun _ _ _ _ => F.faithful cords,rfl,cords⟩

theorem chart : ∃ ch ∈ matchings (allowedChords K.m F.word),
    ∃ D : G.Chart K.area (F.word.length+K.m) (base K.m F.word ++ ch), D.ExactEdges := by
  obtain ⟨ch,h,D,ex,_⟩ := F.chart_with
  exact ⟨_,h,D,ex⟩

#print axioms chart
end Network.Net.Family.Panel.Numbering
end

/- 73. Selection/Limited.lean -/
section
/-! Impose additional restrictions on representatives. All pairs of dense
partners remain set aside. The proof here only imposes the extra condition
on sparse cycles, where the given restriction can matter. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C}

theorem Policy.Limits.pinned {P : b.Policy} {R : b.Requests} {Q : V → Prop}
    (l : P.Limits R Q) (r : b.Rules) :
    ∃ f, b.Solution f ∧ (∀ c, ¬b.Dense c → Q (f c)) ∧
      ∀ c, b.Forced c → f c = P.f c := by
  obtain ⟨g,hg⟩ := P.stages_with R r l 3
  have full : P.Through R 3 g := fun c lt s => (hg c lt s).1
  obtain ⟨f,sol,same⟩ := b.assemble r (P.sparse R r full)
  refine ⟨f,sol,?_,?_⟩
  · intro c hs
    rw [same _ hs]
    exact (hg _ (Nat.lt_succ_of_le (b.bound _)) hs).2
  intro c fc
  have s := b.forced_sparse r fc
  rw [same c s]
  rcases (full _ (Nat.lt_succ_of_le (b.bound _)) s).2.2.2 with h|h
  · exact h.2
  exact False.elim (h.1 fc)

theorem Policy.Limits.solve {P : b.Policy} {R : b.Requests} {Q : V → Prop}
    (l : P.Limits R Q) (r : b.Rules) :
    ∃ f, b.Solution f ∧ ∀ c, ¬b.Dense c → Q (f c) := by
  obtain ⟨f,sol,safe,_⟩ := l.pinned r
  exact ⟨f,sol,safe⟩

theorem Solution.no_conflict {f : C → V} (sol : b.Solution f) {c d : C}
    (wc : ¬b.SetAside c) (wd : ¬b.SetAside d) : ¬ b.Conflict (f c) (f d) := by
  intro h
  rcases h with ⟨x,y,hx,xy,hy⟩ | ⟨x,y,hx,xy,hy⟩ | ⟨x,y,hx,xy,hy⟩
  · have no := (sol.safe c wc).1 _ _ hx xy
    rw [(b.near_own hy).trans (sol.correct d wd).1] at no
    exact no hy
  · have no := (sol.safe d wd).1 _ _ hx xy
    rw [(b.near_own hy).trans (sol.correct c wc).1] at no
    exact no hy
  · have no := (sol.safe c wc).2 _ _ hx xy
    rw [(b.hit_own hy).trans (sol.correct d wd).1] at no
    exact no hy

def Avoids (b : Board V C) (ban : V → Prop) (e : V) :=
  ∀ p, b.Hit e p → ¬ban p

theorem avoids_supported {ban : V → Prop}
    (clean : ∀ x y, ban x → b.Adj x y → ¬b.Shared y)
    {e : V} (sup : b.Supported e) : b.Avoids ban e := by
  intro p hp bad
  obtain ⟨t,adj,share⟩ := sup _ hp
  exact clean p t bad adj share

theorem Policy.ind_avoid (P : b.Policy) (r : b.Rules) {c : C}
    (s : ¬b.Dense c) (nf : ¬b.Forced c) (nd : ¬b.Defer c) :
    b.Independent c P.Avoid := by
  intro x y hx ha ax ay'
  by_cases m : b.mark x
  · exact P.clean_not_avoid (r.mark_adj ha m) ay'
  by_cases n : b.mark y
  · exact P.clean_not_avoid (r.mark_adj (b.adj_sym ha) n) ax
  exact P.bad_independent r s nf nd hx ha (ax.resolve_right m) (ay'.resolve_right n)

theorem Policy.ban_left (P : b.Policy) (r : b.Rules) {R : b.Requests} {e : V}
    (h : R.Ban e) (bad : P.Avoid (b.prev e)) : P.Block (b.prev e) := by
  obtain ⟨_,_,p,_⟩ := R.ends h
  obtain ⟨v,ev,hv⟩ := b.upward p
  exact P.avoid_adj r (b.adj_prev _) bad ev hv

theorem Policy.ban_right (P : b.Policy) (r : b.Rules) {R : b.Requests} {e : V}
    (h : R.Ban e) (bad : P.Avoid (b.next (b.next e))) : P.Block (b.next (b.next e)) := by
  obtain ⟨_,_,_,p,_⟩ := R.ends h
  obtain ⟨v,ev,hv⟩ := b.upward p
  exact P.avoid_adj r (b.adj_sym (b.adj_next _)) bad ev hv

/-- For odd orders the fourth power of next has no fixed point.
This is used when choosing on the opposite side of the same link. -/
theorem nx4 (b : Board V C) (p : V) : b.next (b.next (b.next (b.next p))) ≠ p := by
  intro eq
  obtain ⟨k,h⟩ := b.odd p
  have four : ∀ j, walk b.next (4*j) p = p := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ, walk_add,ih]
      exact eq
  by_cases even : k % 2 = 0
  · rw [show 2*k+1 = 4*(k/2)+1 by omega,walk_add,four] at h
    exact b.len1 _ h
  rw [show 2*k+1 = 4*(k/2)+3 by omega,walk_add,four] at h
  exact b.len1 _ ((congrArg b.next h).symm.trans eq)

end Selection.Board
end

/- 74. Selection/Outside.lean -/
section
/-! When the root is outside the cycles, omit contacts at that particular
center. Both incident positions will be avoided in the final solution. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {x y g e : V} {c d : C} {ban : V → Prop}

def omitAt (b : Board V C) (ban : V → Prop) : Board V C :=
  { b with meet := fun p q => b.meet p q ∧ ¬ ban p ∧ ¬ ban q }

theorem omit_shared (s : (b.omitAt ban).Shared x) : b.Shared x := by
  obtain ⟨p,u⟩ := s
  exact ⟨p,u.1⟩

theorem omit_clean (h : b.Clean x) : (b.omitAt ban).Clean x :=
  ⟨h.1,h.2.1,fun s => h.2.2 (omit_shared s)⟩

theorem omit_rules (r : b.Rules) (ban : V → Prop) : (b.omitAt ban).Rules := by
  refine ⟨r.link_sym,r.link_fun,r.link_diff,r.link_top,?_,?_,?_,?_,?_,r.mark_free,
    ?_,r.mark_two,?_,r.target,?_,?_,?_⟩
  · intro x h
    exact r.len3 (h.imp id omit_shared)
  · exact fun ⟨m,p,q⟩ => ⟨r.meet_sym m,q,p⟩
  · exact fun h => r.meet_diff h.1
  · exact fun h j ne => ⟨r.meet_clique h.1 j.1 ne,h.2.1,j.2.2⟩
  · exact fun s => r.shared_free (omit_shared s)
  · exact fun a m => omit_clean (r.mark_adj a m)
  · exact fun a l s => r.link_adj a l (omit_shared s)
  · exact fun a h j => r.adj_types a h.1 j.1
  · exact fun a h j => r.adj_down a h.1 j.1
  · exact fun a h j => r.transfer a h.1 j.1

theorem restore_solution (r : b.Rules) {f : C → V} (s : (b.omitAt ban).Solution f)
    (safe : ∀ c, ¬b.SetAside c → b.Avoids ban (f c)) : b.Solution f := by
  refine ⟨s.correct,fun c wc => ⟨(s.safe c wc).1,?_⟩⟩
  intro p q h m i
  have wq : ¬b.SetAside (b.own q) := by
    exact fun t => ((b.dense_info r t.1).2.1 _ rfl).1 ⟨p,r.meet_sym m⟩
  exact (s.safe c wc).2 _ _ h ⟨m,safe c wc _ h,safe _ wq _ i⟩ i

structure Outside (b : Board V C) (ban : V → Prop) : Prop where
  clean : ∀ {p}, ban p → b.Clean p
  next : ∀ {p q}, ban p → b.Adj p q → b.Clean q
  unique : ∀ {p q}, ban p → ban q → b.rk p = b.rk q → p = q

namespace Outside
variable (o : b.Outside ban)
include o

theorem sparse (g : ban x) : ¬b.Dense (b.own x) :=
  fun h => (h x rfl).elim (o.clean g).1 (o.next g (b.adj_next x)).1

theorem silent {x y : V} (hx : ban x) (h : b.Hit e x) (i : b.Hit e y) : b.Clean y := by
  by_cases eq : x = y
  · exact eq ▸ o.clean hx
  exact o.next hx (b.two_hit h i eq)

theorem linked (h : b.Hit e x) (l : b.Linked x) : b.Avoids ban e :=
  fun _ i j => (o.silent j i h).1 l

theorem alone (g : ban x) (h : b.own e = b.own x) (skip : ¬b.Hit e x) : b.Avoids ban e := by
  intro p hp bp
  exact skip (o.unique bp g (congrArg b.rank ((b.hit_own hp).trans h)) ▸ hp)

theorem limits (r : b.Rules) (P : b.Policy) (R : b.Requests)
    (fixed : ∀ c, b.Forced c → b.Avoids ban (P.f c)) :
    P.Limits R (b.Avoids ban) := by
  refine ⟨fixed,fun _ _ h => avoids_supported (fun _ _ bp a => (o.next bp a).2.2) h,?_⟩
  intro c s nf nd
  let B := fun p => P.Avoid p ∨ ban p
  have ind : b.Independent c B := by
    intro p q op a u v
    rcases u with h|h <;> rcases v with j|j
    · exact P.ind_avoid r s nf nd op a h j
    · exact P.clean_not_avoid (o.next j (b.adj_sym a)) h
    · exact P.clean_not_avoid (o.next h a) j
    exact b.adj_diff a (o.unique h j (congrArg b.rank (b.adj_own a)))
  have flank : ∀ p, b.own p = c → R.Ban p → B (b.prev p) → B (b.next (b.next p)) → False := by
    intro p _ h hl hr
    obtain ⟨_,_,a,d,_⟩ := R.ends h
    obtain ⟨u,pu,_⟩ := a.2.1
    obtain ⟨v,qv,_⟩ := d.2.1
    have l := hl.resolve_right (fun t => (o.next t (b.adj_prev p)).2.2 ⟨_,pu⟩)
    have j := hr.resolve_right (fun t => (o.next t (b.adj_sym (b.adj_next _))).2.2 ⟨_,qv⟩)
    exact P.flank r R h (P.ban_left r h l) (P.ban_right r h j)
  obtain ⟨e,oe,ok,free⟩ := b.free_edge c _ R.Ban ind (fun _ _ => R.matching) flank
  exact ⟨e,oe,fun p h v => ok p h (.inl v),free,fun p h v => ok p h (.inr v)⟩

theorem solve (r : b.Rules) (A : b.Arrows)
    (fixed : ∀ c, b.Forced c → b.Avoids ban (A.first c)) :
    ∃ f, b.Solution f ∧ ∀ c, ¬b.SetAside c → b.Avoids ban (f c) := by
  obtain ⟨R⟩ := b.requests r
  obtain ⟨P,_,choice⟩ := A.policy_choice r
  have safe : ∀ c, b.Forced c → b.Avoids ban (P.f c) := by
    intro c fc
    rcases choice c with eq | ⟨_,⟨p,hp,l⟩,_⟩
    · rw [eq]; exact fixed c fc
    exact o.linked hp l
  obtain ⟨f,sol,away⟩ := (o.limits r P R safe).solve r
  refine ⟨f,sol,?_⟩
  intro c wc p hit bp
  have eq := (b.hit_own hit).trans (sol.correct c wc).1
  exact away c (eq ▸ o.sparse bp) _ hit bp

end Outside
end Selection.Board
end

/- 75. Selection/Stuck.lean -/
section
/-! Try both directions beyond every link to an assigned partner.
Failure forces an almost dense cycle with a single longer gap. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {g x p q : V} {c d : C} {ban : V → Prop}

def LinkTo (b : Board V C) (p : V) (d : C) := ∃ t, b.link p t ∧ b.own t = d
theorem LinkTo.linked (l : b.LinkTo p d) : b.Linked p := ⟨_,l.choose_spec.1⟩

/-- The gap of length three has g as its middle position. -/
structure Gap (b : Board V C) (g : V) (d : C) : Prop where
  clean : b.Clean g
  flank : ∀ {x}, b.Adj g x → b.Clean x
  plus : b.LinkTo (b.next (b.next g)) d
  minus : b.LinkTo (b.prev (b.prev g)) d
  cover : ∀ x, b.own x = b.own g →
    x = g ∨ b.LinkTo x d ∨ b.next x = g ∨ b.LinkTo (b.next x) d

structure Stuck (b : Board V C) (g : V) (d : C) : Prop where
  part : b.Partner (b.own g) d
  need : ∀ e, b.Facing (b.own g) d e → b.Hit e g

theorem Facing.link_after (r : b.Rules) (h : b.LinkTo p d)
    (n : ¬b.Linked (b.next p)) (t : ¬b.Linked (b.next (b.next p))) :
    b.Facing (b.own p) d (b.next p) := by
  have l := h.linked
  have f : ¬b.mark (b.next p) := fun m =>
    (r.mark_adj (b.adj_sym (b.adj_next _)) m).1 l
  have k : ¬b.mark (b.next (b.next p)) := fun m =>
    (r.mark_two (b.two_sym (b.two_next _)) m).1 l
  exact .ofFirst ⟨b.onext _,⟨n,f,r.link_adj (b.adj_next _) l⟩,⟨t,k⟩,
    .inr (by rw [b.pn]; exact h)⟩

theorem Facing.link_before (r : b.Rules) (h : b.LinkTo p d)
    (n : ¬b.Linked (b.prev p)) (t : ¬b.Linked (b.prev (b.prev p))) :
    b.Facing (b.own p) d (b.prev (b.prev p)) := by
  have l := h.linked
  have f : ¬b.mark (b.prev p) := fun m => (r.mark_adj (b.adj_prev p) m).1 l
  have k : ¬b.mark (b.prev (b.prev p)) := fun m =>
    (r.mark_two (.inl (by simp)) m).1 l
  refine ⟨by simp,?_,.inr ?_⟩
  · rintro _ (rfl | rfl)
    · exact ⟨t,k⟩
    simpa using And.intro n f
  rw [b.np,b.np]
  exact ⟨⟨n,f,r.link_adj (b.adj_sym (b.adj_prev p)) l⟩,.inr h⟩

theorem LinkTo.neighbor (h : b.LinkTo p d) (r : b.Rules)
    (close : b.Adj p x ∨ b.Two p x) (l : b.Linked x) : b.LinkTo x d := by
  obtain ⟨q,pq,oq⟩ := h
  obtain ⟨y,xy⟩ := l
  exact ⟨_,xy,(r.target close pq xy).symm.trans oq⟩

namespace Stuck
variable (s : b.Stuck g d) (r : b.Rules) (cl : b.Clean g)
    (ne : ∀ {x}, b.Adj g x → b.Clean x)

include s r ne

theorem forward (op : b.own p = b.own g) (l : b.LinkTo p d)
    (abs : ¬ b.LinkTo (b.next p) d) (abs' : ¬ b.LinkTo (b.next (b.next p)) d) :
    b.next (b.next p) = g := by
  have step := Facing.link_after r l (fun a => abs (l.neighbor r (.inl (b.adj_next _)) a))
    (fun a => abs' (l.neighbor r (.inr (b.two_next _)) a))
  rcases s.need _ (op ▸ step) with h|h
  · exact False.elim ((ne (.inr h.symm)).1 l.linked)
  exact h.symm

theorem backward (op : b.own p = b.own g) (l : b.LinkTo p d)
    (abs : ¬ b.LinkTo (b.prev p) d) (abs' : ¬ b.LinkTo (b.prev (b.prev p)) d) :
    b.prev (b.prev p) = g := by
  have step := Facing.link_before r l
    (fun a => abs (l.neighbor r (.inl (b.adj_sym (b.adj_prev _))) a))
    (fun a => abs' (l.neighbor r (.inr (.inr (by simp))) a))
  rcases s.need _ (op ▸ step) with h|h
  · exact h.symm
  rw [b.np] at h
  exact False.elim ((ne (.inl (by rw [h,b.np]))).1 l.linked)

include cl

theorem shape : b.Gap g d := by
  obtain ⟨u,v,ou,ov,uv⟩ := s.part
  have init : b.LinkTo u d := ⟨v,uv,ov⟩
  have minus : b.LinkTo (b.prev (b.prev g)) d := by
    obtain ⟨p,op,h,bad⟩ := b.boundary (fun p => b.LinkTo p d ∨ b.LinkTo (b.next p) d)
      ou (.inl init) (fun t => t.elim (fun a => cl.1 a.linked)
        (fun a => (ne (b.adj_next _)).1 a.linked))
    have no := not_or.mp bad
    have l := h.resolve_right no.1
    rw [←s.forward r ne (op.trans ou) l no.1 no.2,b.pn,b.pn]
    exact l
  have plus : b.LinkTo (b.next (b.next g)) d := by
    obtain ⟨p,op,h,bad⟩ := b.boundary_rev (fun p => b.LinkTo p d ∨ b.LinkTo (b.prev p) d)
      ou (.inl init) (fun t => t.elim (fun a => cl.1 a.linked)
        (fun a => (ne (b.adj_sym (b.adj_prev _))).1 a.linked))
    have no := not_or.mp bad
    have l := h.resolve_right no.1
    rw [←s.backward r ne (op.trans ou) l no.1 no.2,b.np,b.np]
    exact l
  refine ⟨cl,ne,plus,minus,?_⟩
  let cond := fun x => x = g ∨ b.LinkTo x d ∨ b.next x = g ∨ b.LinkTo (b.next x) d
  intro x ox
  apply b.forward cond ox.symm (.inl rfl)
  rintro p op (rfl|l|z|l)
  · exact .inr (.inr (.inr plus))
  · by_cases h : b.LinkTo (b.next p) d
    · exact .inr (.inl h)
    by_cases k : b.LinkTo (b.next (b.next p)) d
    · exact .inr (.inr (.inr k))
    exact .inr (.inr (.inl (s.forward r ne op l h k)))
  · exact .inl z
  · exact .inr (.inl l)

end Stuck
end Selection.Board
end

/- 76. Selection/Flip.lean -/
section
/-! At a unique link to the requesting cycle, both directions give a
valid initial choice. Reversing it frees the blocked flank without
changing any target or request. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {p q u v x y e : V} {c d : C}

theorem Arrows.change (A : b.Arrows) (c : C) (h : b.Facing c (A.aim c) e) :
    ∃ B : b.Arrows, B.aim = A.aim ∧ B.first c = e := by
  classical
  let f := fun i => if i = c then e else A.first i
  have good : ∀ i, b.Forced i → b.Facing i (A.aim i) (f i) := by
    intro i fi
    unfold f
    split
    · rename_i eq
      exact eq.symm ▸ h
    · exact A.early i fi
  exact ⟨⟨A.aim,f,good,A.backup⟩,rfl,if_pos rfl⟩

theorem unique_free (r : b.Rules) (pq : b.link p q) (few : ¬b.Multi (b.own q))
    (close : b.Adj p x ∨ b.Two p x) (nx : x ≠ p) :
    ¬b.Linked x ∧ ¬b.mark x := by
  constructor
  · rintro ⟨v,xv⟩
    have diff : q ≠ v := fun eq =>
      nx (r.link_fun (r.link_sym xv) (eq ▸ r.link_sym pq : b.link v p))
    exact few ⟨q,v,rfl,(r.target close pq xv).symm,⟨_,r.link_sym pq⟩,⟨_,r.link_sym xv⟩,diff⟩
  · intro mark
    rcases close with h|h
    · exact (r.mark_adj (b.adj_sym h) mark).1 ⟨_,pq⟩
    exact (r.mark_two (b.two_sym h) mark).1 ⟨_,pq⟩

theorem unique_flip (r : b.Rules) (pq : b.link p q) (few : ¬b.Multi (b.own q))
    (t : V) : ∃ e, b.Facing (b.own p) (b.own q) e ∧ ¬b.Hit e t := by
  have both := fun {t} (close : b.Adj p t ∨ b.Two p t) => unique_free r pq few close
  have forward : b.Facing (b.own p) (b.own q) (b.next p) := by
    have adj := b.adj_next p
    have d := both (.inl adj) (b.len1 _)
    apply Facing.ofFirst
    exact ⟨b.onext _,⟨d.1,d.2,r.link_adj adj ⟨_,pq⟩⟩,both (.inr (b.two_next _)) (b.len2 _),
      .inr ⟨q,by simpa using pq,rfl⟩⟩
  have backward : b.Facing (b.own p) (b.own q) (b.prev (b.prev p)) := by
    have adj := b.adj_sym (b.adj_prev p)
    have u := both (.inl adj) (b.adj_diff adj).symm
    have two : b.Two p (b.prev (b.prev p)) := .inr (by simp)
    have v := both (.inr two) (fun he => b.len2 p ((congrArg (fun u => b.next (b.next u)) he).symm.trans (by simp)))
    refine ⟨by simp,?_,.inr ?_⟩
    · rintro _ (rfl|rfl)
      · exact v
      simpa using u
    · rw [b.np,b.np]
      exact ⟨⟨u.1,u.2,r.link_adj adj ⟨_,pq⟩⟩,.inr ⟨_,pq,rfl⟩⟩
  have not3 := r.len3 (x := p) (.inl ⟨q,pq⟩)
  by_cases hit : b.Hit (b.next p) t
  · refine ⟨_,backward,?_⟩
    rintro (t1 | t1)
    · have ht : b.next (b.next t) = p := by rw [t1]; simp
      rcases hit with rfl|rfl
      · exact not3 ht
      exact b.nx4 p ht
    · have ht : b.next t = p := by rw [t1]; simp
      rcases hit with rfl|rfl
      · exact b.len2 _ ht
      exact not3 ht
  exact ⟨_,forward,hit⟩

/-- The center at y belongs to a request from d. The neighboring x
is blocked by a fixed choice. Another policy frees both positions. -/
theorem Arrows.unblock (A : b.Arrows) (r : b.Rules) {P : b.Policy}
    (aim : P.a = A.aim) (adj : b.Adj x y) (bl : P.Block x)
    (de : b.Defer d) (ex : b.Exclusive d y) :
    ∃ Q : b.Policy, ¬Q.Block x ∧ ¬Q.Block y := by
  obtain ⟨c,sx⟩ := bl
  obtain ⟨v,yv,ov⟩ := ex.2.1
  obtain ⟨ns,xu,ou,ru⟩ := P.usage r sx
  have rv := (r.adj_types adj xu yv).symm.trans ru
  have ne : c ≠ d := fun eq => de.2.1 (eq ▸ sx.1)
  have ac := (P.force r adj sx yv ov rv ne).1
  have target := (congrFun aim c).symm.trans ac
  have wit := (P.witness c sx.1 ns).witness ns
  rw [ac] at wit
  obtain ⟨q,pq,oq⟩ := wit.resolve_left (fun h => ne h.2.symm)
  have few : ¬b.Multi d := (b.flexible_info ⟨by rw [←ov]; exact rv,de.1,de.2.1⟩).2
  obtain ⟨e,face,skip⟩ := unique_flip r pq (oq.symm ▸ few) (b.focus (P.f c))
  rw [b.back_own,P.own c sx.1,oq,←target] at face
  obtain ⟨B,ab,eb⟩ := A.change c face
  obtain ⟨Q,_,choice⟩ := B.policy_choice r
  have bc := (congrFun ab c).trans target
  have same : Q.f c = e := by
    rcases choice c with eq|⟨ad,_⟩
    · exact eq.trans eb
    exact False.elim (de.2.1 (bc ▸ ad.2.1))
  refine ⟨Q,?_,?_⟩
  · rintro ⟨i,fi,p,hp,xp⟩
    have eq := (b.binary r adj xu yv).1 _ xp
    have ic : i = c := (Q.own i fi).symm.trans ((b.hit_own hp).symm.trans
      ((congrArg b.own eq).trans ou))
    subst i
    exact skip (same ▸ eq ▸ hp)
  · rintro ⟨i,fi,p,hp,yp⟩
    have eq := (Q.own i fi).symm.trans ((b.hit_own hp).symm.trans (ex.2.2.1 p yp))
    exact de.2.1 (eq ▸ fi)

#print axioms Arrows.unblock
end Selection.Board
end

/- 77. Selection/Gap.lean -/
section
/-! Locate the only possible exceptional gap. All its positions other
than the prescribed one are linked or next to a link. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {g x p q : V} {c d : C} {ban : V → Prop}

theorem Facing.mark_flip (r : b.Rules) (m : b.mark p)
    (near : ∀ {x}, b.Adj g x → b.Clean x) :
    ∃ e, b.Facing (b.own p) (b.own p) e ∧ ¬b.Hit e g := by
  have forward : b.Facing (b.own p) (b.own p) (b.next p) :=
    .ofFirst ⟨b.onext _,r.mark_adj (b.adj_next _) m,r.mark_two (b.two_next _) m,
      .inl ⟨by simpa using m,rfl⟩⟩
  have backward : b.Facing (b.own p) (b.own p) (b.prev (b.prev p)) := by
    have cl := r.mark_adj (b.adj_sym (b.adj_prev p)) m
    refine ⟨by simp,?_,.inr ?_⟩
    · rintro _ (rfl|rfl)
      · exact r.mark_two (.inr (by simp)) m
      simpa using And.intro cl.1 cl.2.1
    rw [b.np,b.np]
    exact ⟨cl,.inl ⟨m,rfl⟩⟩
  by_cases h : b.Hit (b.next p) g
  · have far := h.resolve_left (fun eq => (near (.inr eq.symm)).2.1 m)
    refine ⟨_,backward,?_⟩
    rintro (u|u)
    · have t : b.next (b.next g) = p := by rw [u]; simp
      rw [far] at t
      exact b.nx4 _ t
    · rw [b.np] at u
      exact (near (.inl (by rw [u,b.np]))).2.1 m
  exact ⟨_,forward,h⟩

def Resolved (b : Board V C) (ban : V → Prop) :=
  ∃ f, b.Solution f ∧ ∀ c, ¬b.SetAside c → b.Avoids ban (f c)

theorem Outside.reduce (o : b.Outside ban) (r : b.Rules) :
    b.Resolved ban ∨ ∃ g d, ban g ∧ b.Gap g d := by
  apply otherwise
  intro fail
  obtain ⟨A⟩ := b.arrows r
  have block : ∃ g, ban g ∧ b.Forced (b.own g) ∧ b.Hit (A.first (b.own g)) g := by
    apply Classical.byContradiction
    intro no
    apply fail
    apply o.solve r A
    intro c fc g hit bg
    have eq := (b.hit_own hit).trans (A.early _ fc).own
    exact no ⟨g,bg,eq.symm ▸ fc,by rw [eq]; exact hit⟩
  obtain ⟨g,bg,fg,_⟩ := block
  let c := b.own g
  have need : ∀ e, b.Facing c (A.aim c) e → b.Hit e g := by
    intro e he
    obtain ⟨B,_,use⟩ := A.change c he
    apply Classical.byContradiction
    intro skip
    apply fail
    apply o.solve r B
    intro d fd p hit bp
    have od := (b.hit_own hit).trans (B.early _ fd).own
    have eq := o.unique bp bg (show b.rk p = b.rk g from
      (congrArg b.rank od).trans ((b.forced_top r fd).trans (b.forced_top r fg).symm))
    have dc : d = c := od.symm.trans (congrArg b.own eq)
    rw [dc,use,eq] at hit
    exact skip hit
  have anchor : ∃ p, b.own p = c ∧ b.Anchor c (A.aim c) p := by
    have early := A.early c fg
    rcases early.dir with h|h
    · exact ⟨_,(b.oprev _).trans early.own,h.2⟩
    · exact ⟨_,(b.onext _).trans ((b.onext _).trans early.own),h.2⟩
  obtain ⟨p,op,ap⟩ := anchor
  rcases ap with ⟨m,eq⟩|⟨u,pu,ou⟩
  · obtain ⟨e,he,skip⟩ := Facing.mark_flip r m (o.next bg)
    rw [op] at he
    exact False.elim (skip (need e (eq.symm ▸ he)))
  have stuck : b.Stuck g (A.aim c) := ⟨⟨p,u,op,ou,pu⟩,need⟩
  exact ⟨g,_,bg,stuck.shape r (o.clean bg) (o.next bg)⟩

namespace Gap
variable (h : b.Gap g d) (r : b.Rules)
include h

theorem sparse : ¬ b.Dense (b.own g) :=
  fun hd => (hd _ rfl).elim h.clean.1 (h.flank (b.adj_next g)).1

theorem touched (op : b.own p = b.own g) (ne : p ≠ g) :
    b.LinkTo p d ∨ ∃ q, b.Adj p q ∧ b.LinkTo q d := by
  rcases h.cover p op with bad|l|e|l
  · contradiction
  · exact .inl l
  · have alt := h.cover (b.prev p) ((b.oprev p).trans op)
    rw [b.np] at alt
    rcases alt with bad|l|bad|l
    · exact False.elim (b.gap (bad.trans e.symm))
    · exact .inr ⟨_,b.adj_sym (b.adj_prev p),l⟩
    · contradiction
    exact .inl l
  exact .inr ⟨_,b.adj_next _,l⟩

include r

theorem targets (op : b.own p = b.own g) (pq : b.link p q) : b.own q = d := by
  rcases h.touched op (fun eq => h.clean.1 ⟨_,eq ▸ pq⟩) with ⟨v,pv,ov⟩|⟨z,a,v,zv,ov⟩
  · exact (congrArg b.own (r.link_fun pq pv)).trans ov
  exact (r.target (.inl a) pq zv).trans ov

theorem quiet (op : b.own p = b.own g) : ¬b.mark p ∧ ¬b.Shared p := by
  by_cases eq : p = g
  · exact eq.symm ▸ h.clean.2
  rcases h.touched op eq with l|⟨z,a,l⟩
  · exact ⟨fun m => r.mark_free m l.linked,fun s => (r.shared_free s).1 l.linked⟩
  exact ⟨fun m => (r.mark_adj a m).1 l.linked,r.link_adj (b.adj_sym a) l.linked⟩

theorem different : b.own g ≠ d := by
  obtain ⟨y,xy,oy⟩ := h.plus
  have no := r.link_diff xy
  simpa [oy] using no

theorem multi : b.Multi d := by
  obtain ⟨y,xy,oy⟩ := h.plus
  obtain ⟨u,vu,ou⟩ := h.minus
  refine ⟨y,u,oy,ou,⟨_,r.link_sym xy⟩,⟨_,r.link_sym vu⟩,?_⟩
  rintro rfl
  have eq := r.link_fun (r.link_sym xy) (r.link_sym vu)
  exact b.nx4 g (by rw [show b.next (b.next (b.next (b.next g))) =
      b.next (b.next (b.prev (b.prev g))) from congrArg (fun p => b.next (b.next p)) eq]; simp)

theorem top : b.rk g = 2 := by
  obtain ⟨y,xy,_⟩ := h.plus
  simpa using r.link_top xy

theorem partner (s : ¬b.Dense d) : b.Forced d := by
  by_cases m : b.HasMark d
  · obtain ⟨y,xy,oy⟩ := h.plus
    exact .inl ⟨m,oy ▸ r.link_top (r.link_sym xy)⟩
  exact .inr ⟨s,m,h.multi r⟩

end Gap
end Selection.Board
end

/- 78. Selection/Lengths.lean -/
section
/-! Distinguish pentagons from the longer cycles. We use only the
first six positions, so no cardinality theory is needed. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {p x y z g : V} {c d : C}

def Five (b : Board V C) (c : C) := ∀ t, b.own t = c → walk b.next 5 t = t

theorem five_of (b : Board V C) (x : V) (h : walk b.next 5 x = x) : b.Five (b.own x) := by
  intro p hp
  apply b.forward (fun t => walk b.next 5 t = t) hp.symm h
  intro t _ a
  exact congrArg b.next a

theorem walk_6 (b : Board V C) (p : V) (long : b.next (b.next (b.next p)) ≠ p) :
    walk b.next 6 p ≠ p := by
  intro eq
  obtain ⟨k,h⟩ := b.odd p
  have six : ∀ j, walk b.next (6*j) p = p := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ,walk_add,ih]
      exact eq
  by_cases h0 : k%3 = 0
  · rw [show 2*k+1=6*(k/3)+1 by omega,walk_add,six] at h
    exact b.len1 _ h
  by_cases h1 : k%3 = 1
  · rw [show 2*k+1=6*(k/3)+3 by omega,walk_add,six] at h
    exact long h
  rw [show 2*k+1=6*(k/3)+5 by omega,walk_add,six] at h
  exact b.len1 p ((congrArg b.next h).symm.trans eq)

theorem short_inj (b : Board V C) (hp : b.own p = c) (nf : ¬ b.Five c)
    (long : b.next (b.next (b.next p)) ≠ p) {i j : Nat} (hi : i ≤ 6) (hj : j ≤ 6)
    (eq : walk b.next i p = walk b.next j p) : i = j := by
  have six := b.walk_6 p long
  have five : walk b.next 5 p ≠ p := fun h => nf (hp ▸ b.five_of _ h)
  have four := b.nx4 p
  have aux : ∀ u v : Nat, u ≤ v → v ≤ 6 → walk b.next u p = walk b.next v p → u = v := by
    intro u v le bound same
    have st : walk b.next (v-u) p = p := by
      have ht : walk b.next (v-u+u) p = walk b.next u p := by
        rw [Nat.sub_add_cancel le]; exact same.symm
      rw [walk_add] at ht
      generalize v-u = a at *
      clear same
      suffices ∀ k, walk b.next k (walk b.next a p) = walk b.next k p → walk b.next a p = p from
        this u ht
      intro k
      induction k with
      | zero => exact id
      | succ k ih => exact fun h => ih (b.next_inj h)
    have values : v-u = 0 ∨ v-u = 1 ∨ v-u = 2 ∨ v-u = 3 ∨ v-u = 4 ∨ v-u = 5 ∨ v-u = 6 := by omega
    rcases values with z|z|z|z|z|z|z
    · omega
    all_goals rw [z] at st
    · exact False.elim (b.len1 _ st)
    · exact False.elim (b.len2 _ st)
    · exact False.elim (long st)
    · exact False.elim (four st)
    · exact False.elim (five st)
    · exact False.elim (six st)
  exact (Nat.le_total i j).elim (fun le => aux _ _ le hj eq)
    (fun le => (aux _ _ le hi eq.symm).symm)

theorem Five.all (h : b.Five c) (op : b.own p = c) (ox : b.own x = c) :
    x = p ∨ x = b.next p ∨ x = b.next (b.next p) ∨
    x = b.prev (b.prev p) ∨ x = b.prev p := by
  have stop : b.next (b.next (b.next p)) = b.prev (b.prev p) := by
    apply b.next_inj
    apply b.next_inj
    rw [b.np,b.np]
    exact h _ op
  apply b.forward (fun t => t = p ∨ t = b.next p ∨ t = b.next (b.next p) ∨
    t = b.prev (b.prev p) ∨ t = b.prev p) (op.trans ox.symm) (.inl rfl)
  rintro t _ (rfl|rfl|rfl|rfl|rfl) <;> simp [stop]

theorem Five.adj (h : b.Five (b.own p)) :
    b.Adj (b.next (b.next p)) (b.prev (b.prev p)) := by
  left
  apply b.next_inj
  apply b.next_inj
  rw [b.np,b.np]
  exact h p rfl

theorem Gap.ne3 (h : b.Gap g d) :
    b.next (b.next (b.next g)) ≠ g := by
  intro eq
  exact (h.flank (.inr eq)).1 h.plus.linked

theorem Gap.five_links (h : b.Gap g d) (five : b.Five (b.own g))
    (ox : b.own x = b.own g) (l : b.Linked x) :
    x = b.next (b.next g) ∨ x = b.prev (b.prev g) := by
  rcases five.all rfl ox with k|k|k|k|k
  · exact False.elim (h.clean.1 (k ▸ l))
  · exact False.elim ((h.flank (b.adj_next _)).1 (k ▸ l))
  · exact .inl k
  · exact .inr k
  · exact False.elim ((h.flank (b.adj_sym (b.adj_prev _))).1 (k ▸ l))

theorem Gap.few (h : b.Gap g d) (r : b.Rules) (five : b.Five (b.own g)) :
    Small (fun p => b.LinkTo p (b.own g)) := by
  obtain ⟨u,pu,_⟩ := h.plus
  obtain ⟨v,qv,_⟩ := h.minus
  apply small_fiber (x := u) (y := v)
  rintro t ⟨w,tw,ow⟩
  have wt := r.link_sym tw
  rcases h.five_links five ow ⟨_,wt⟩ with eq|eq
  · exact .inl (r.link_fun (eq ▸ wt) pu)
  exact .inr (r.link_fun (eq ▸ wt) qv)

end Selection.Board
end

/- 79. Selection/Interim.lean -/
section
/-! When the cycle to be postponed has length five, and the other cycle
is longer, do not choose the edge flanked by both of their links. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {g x p q e : V} {c d : C} {ban : V → Prop}

def Both (b : Board V C) (e : V) (c : C) :=
  b.LinkTo (b.prev e) c ∧ b.LinkTo (b.next (b.next e)) c

theorem Both.target {x' : C} (both : b.Both e c) (r : b.Rules) (h : b.Facing d x' e) :
    x' = c := by
  have aux : ∀ p, b.LinkTo p c → b.Anchor d x' p → x' = c := by
    rintro p ⟨q,pq,oq⟩ (⟨m,_⟩ | ⟨u,pu,ou⟩)
    · exact False.elim (r.mark_free m ⟨_,pq⟩)
    exact ou.symm.trans ((congrArg b.own (r.link_fun pu pq)).trans oq)
  rcases h.dir with h|h
  · exact aux _ both.1 h.2
  exact aux _ both.2 h.2

theorem Both.replace (both : b.Both e c) (r : b.Rules) (oe : b.own e = d)
    (few : Small (fun t => b.LinkTo t c)) (nf : ¬b.Five d) :
    ∃ u, b.Facing d c u ∧ ¬b.Both u c := by
  let p := b.prev e
  let q := b.next (b.next e)
  have op : b.own p = d := (b.oprev _).trans oe
  have oq : b.own q = d := by simp [q,oe]
  have first : b.LinkTo p c := both.1
  have last : b.LinkTo q c := both.2
  have eq : walk b.next 3 p = q := by simp [p,walk,q]
  have long := r.len3 (.inl first.linked)
  have neq : ∀ i j : Nat, i ≤ 6 → j ≤ 6 → i ≠ j → walk b.next i p ≠ walk b.next j p :=
    fun _ _ hi hj ne h => ne (b.short_inj op nf long hi hj h)
  have dis : ∀ i : Nat, 3 < i → i ≤ 6 → ¬ b.LinkTo (walk b.next i p) c := by
    intro i lo hi other
    rcases few p q _ first last other with bad|bad|bad
    · exact neq 0 3 (by decide) (by decide) (by decide) (bad.trans eq.symm)
    · exact neq 0 i (by decide) hi (by omega) bad
    exact neq 3 i (by decide) hi (by omega) (eq.trans bad)
  have n1 : ¬ b.Linked (b.next q) := by
    intro l
    have h := last.neighbor r (.inl (b.adj_next q)) l
    rw [←eq] at h
    exact dis 4 (by decide) (by decide) h
  have n2 : ¬ b.Linked (b.next (b.next q)) := by
    intro l
    have h := last.neighbor r (.inr (b.two_next q)) l
    rw [←eq] at h
    exact dis 5 (by decide) (by decide) h
  refine ⟨_,oq ▸ Facing.link_after r last n1 n2,?_⟩
  intro bad
  have h : b.LinkTo (b.next (b.next (b.next q))) c := bad.2
  rw [←eq] at h
  exact dis 6 (by decide) (by decide) h

namespace Gap
variable (h : b.Gap g d) (r : b.Rules)
include h r

theorem aim (s : ¬b.Dense d) (wide : b.Five (b.own g) → ¬b.Five d) :
    ∃ A : b.Arrows, b.Five (b.own g) → ¬ b.Both (A.first d) (b.own g) := by
  obtain ⟨A⟩ := b.arrows r
  by_cases bad : b.Five (b.own g) ∧ b.Both (A.first d) (b.own g)
  · have start := A.early d (h.partner r s)
    obtain ⟨u,face,no⟩ := bad.2.replace r start.own (h.few r bad.1) (wide bad.1)
    obtain ⟨B,_,use⟩ := A.change d (show b.Facing d (A.aim d) u by
      rw [bad.2.target r start]; exact face)
    exact ⟨B,fun _ => use.symm ▸ no⟩
  exact ⟨A,fun a b => bad ⟨a,b⟩⟩

/-- Produce a preliminary solution ignoring g. Either the partner has
an unlinked choice with controlled outer positions, or none of its
nearby links have the postponed cycle as their target. -/
theorem interim (s : ¬b.Dense d) (wide : b.Five (b.own g) → ¬b.Five d)
    (o : b.Outside ban) (bg : ban g) :
    ∃ f, b.Solution f ∧
      (∀ c, ¬b.SetAside c → c ≠ b.own g → b.Avoids ban (f c)) ∧
      ((b.Plain (f d) ∧ (b.Five (b.own g) → ¬ b.Both (f d) (b.own g))) ∨
        (∀ p, b.Near (f d) p → ¬b.LinkTo p (b.own g))) := by
  obtain ⟨A,wideE⟩ := h.aim r s wide
  obtain ⟨P,_,choice⟩ := A.policy_choice r
  obtain ⟨R⟩ := b.requests r
  let other := fun p => ban p ∧ p ≠ g
  have small : b.Outside other :=
    ⟨fun h => o.clean h.1,fun h => o.next h.1,fun u v => o.unique u.1 v.1⟩
  have safe : ∀ c, b.Forced c → b.Avoids other (P.f c) := by
    intro c fc p hp bad
    have top : b.rk p = 2 := (congrArg b.rank ((b.hit_own hp).trans (P.own c fc))).trans
      (b.forced_top r fc)
    exact bad.2 (o.unique bad.1 bg (top.trans (h.top r).symm))
  obtain ⟨f,sol,avoid,pin⟩ := (small.limits r P R safe).pinned r
  refine ⟨f,sol,?_,?_⟩
  · intro c wc diff p hit bp
    have op := (b.hit_own hit).trans (sol.correct _ wc).1
    exact avoid _ (op ▸ o.sparse bp) _ hit ⟨bp,fun eq => diff (op.symm.trans (congrArg _ eq))⟩
  have fd := h.partner r s
  rw [pin d fd]
  rcases choice d with eq|⟨adj,_,target⟩
  · rw [eq]
    exact .inl ⟨(A.early _ fd).plain,wideE⟩
  right
  rintro p hp ⟨q,pq,oq⟩
  have eq := (target _ _ hp pq).symm.trans oq
  have ns := adj.2.2.2.2.2.1
  have fg := adj.2.1
  rw [eq] at ns fg
  apply ns
  intro u hu
  exact (h.quiet r ((b.hit_own hu).trans (A.early _ fg).own)).2

end Gap
end Selection.Board
end

/- 80. Selection/Attach.lean -/
section
/-! Exclude the specified position and at most two link mates.
A pentagon needs the sharper bound of one mate. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {g x y e : V} {d : C}

theorem walk_own (b : Board V C) (i : Nat) (p : V) :
    b.own (walk b.next i p) = b.own p := by
  induction i with
  | zero => rfl
  | succ i ih => exact (b.onext _).trans ih

theorem first_four (b : Board V C) (p : V)
    (long : b.next (b.next (b.next p)) ≠ p) {i j : Nat}
    (hi : i ≤ 4) (hj : j ≤ 4) (eq : walk b.next i p = walk b.next j p) : i = j := by
  have aux : ∀ k, k ≤ 4 → walk b.next k p = p → k = 0 := by
    intro k hk h
    have opts : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases opts with rfl|rfl|rfl|rfl|rfl
    · rfl
    · exact False.elim (b.len1 _ h)
    · exact False.elim (b.len2 _ h)
    · exact False.elim (long h)
    · exact False.elim (b.nx4 _ h)
  have forward : ∀ u v : Nat, u ≤ v → v ≤ 4 →
      walk b.next u p = walk b.next v p → u = v := by
    intro u v le bound h
    have inj : ∀ k a b', walk b.next k a = walk b.next k b' → a = b' := by
      intro k
      induction k with
      | zero => exact fun _ _ h => h
      | succ k ih => exact fun _ _ t => ih _ _ (b.next_inj t)
    have same : walk b.next (v-u) p = p := by
      apply inj u
      rw [←walk_add,Nat.sub_add_cancel le]
      exact h.symm
    have := aux _ (by omega : v-u ≤ 4) same
    omega
  exact (Nat.le_total i j).elim (fun lt => forward _ _ lt hj eq)
    (fun lt => (forward _ _ lt hi eq.symm).symm)

theorem strip (b : Board V C) (p : V) (long : b.next (b.next (b.next p)) ≠ p)
    (P : V → Prop) (small : Small P)
    (one : b.Five (b.own p) → ∀ x y, P x → P y → b.own x = b.own p → b.own y = b.own p → x = y) :
    ∃ e, b.own e = b.own p ∧ ¬ b.Hit e p ∧ b.Avoids P e := by
  apply Classical.byContradiction
  intro fail
  have get : ∀ i, 0 < i → i ≤ 5 → (i > 3 → ¬ b.Five (b.own p)) →
      ∃ j, (j = i ∨ j = i+1) ∧ P (walk b.next j p) := by
    intro i pos hi large
    have skip : ¬ b.Hit (walk b.next i p) p := by
      have off : ∀ j, i ≤ j → j ≤ i+1 → p ≠ walk b.next j p := by
        intro j ij ji he
        have eq : walk b.next 0 p = walk b.next j p := he
        by_cases le : i ≤ 3
        · have := b.first_four p long (by decide) (by omega : j ≤ 4) eq
          omega
        have := b.short_inj (p := p) rfl (large (by omega)) long (by decide)
          (by omega : j ≤ 6) eq
        omega
      exact fun h => h.elim (off i (by omega) (by omega)) (off (i+1) (by omega) (by omega))
    apply Classical.byContradiction
    intro no
    refine fail ⟨_,b.walk_own i p,skip,?_⟩
    rintro u (rfl|rfl) bad
    · exact no ⟨i,.inl rfl,bad⟩
    exact no ⟨i+1,.inr rfl,bad⟩
  obtain ⟨i,hi,ai⟩ := get 1 (by decide) (by decide) (by omega)
  obtain ⟨j,hj,aj⟩ := get 3 (by decide) (by decide) (by omega)
  have diff : walk b.next i p ≠ walk b.next j p := by
    intro eq
    have := b.first_four p long (by omega : i ≤ 4) (by omega : j ≤ 4) eq
    omega
  have nf : ¬ b.Five (b.own p) :=
    fun t => diff (one t _ _ ai aj (b.walk_own i p) (b.walk_own j p))
  obtain ⟨k,hk,ak⟩ := get 5 (by decide) (by decide) (fun _ => nf)
  rcases (small _ _ _ ai aj ak).resolve_left diff with eq | eq
  · have := b.short_inj rfl nf long (by omega : i ≤ 6) (by omega : k ≤ 6) eq
    omega
  have := b.short_inj rfl nf long (by omega : j ≤ 6) (by omega : k ≤ 6) eq
  omega

namespace Gap
variable (h : b.Gap g d) (r : b.Rules)
include h r

theorem attach (e : V) (he : (b.Plain e ∧ (b.Five (b.own g) → ¬b.Both e (b.own g))) ∨
    (∀ p, b.Near e p → ¬b.LinkTo p (b.own g))) :
    ∃ t, b.own t = b.own g ∧ ¬ b.Hit t g ∧ ¬b.Conflict t e := by
  let P := fun x => ∃ y, b.link x y ∧ (y = b.prev e ∨ y = b.next (b.next e))
  have near : ∀ p, b.Near e p → b.LinkTo p (b.own g) →
      p = b.prev e ∨ p = b.next (b.next e) := by
    intro p np toD
    rcases he with f|avoid
    · exact np.resolve_left (fun hit => (f.1 p hit).1 toD.linked)
    exact False.elim (avoid p np toD)
  have one : b.Five (b.own g) → ∀ x y, P x → P y → b.own x = b.own g → b.own y = b.own g → x = y := by
    rintro five x y ⟨a,xa,ha⟩ ⟨u,yu,hu⟩ ox oy
    have no : ¬b.Both e (b.own g) := fun both => he.elim (fun t => t.2 five both)
      (fun t => t _ (.inr (.inl rfl)) both.1)
    rcases ha with rfl|rfl <;> rcases hu with rfl|rfl
    · exact r.link_fun (r.link_sym xa) (r.link_sym yu)
    · exact False.elim (no ⟨⟨_,r.link_sym xa,ox⟩,⟨_,r.link_sym yu,oy⟩⟩)
    · exact False.elim (no ⟨⟨_,r.link_sym yu,oy⟩,⟨_,r.link_sym xa,ox⟩⟩)
    exact r.link_fun (r.link_sym xa) (r.link_sym yu)
  obtain ⟨t,ot,ng,ok⟩ := b.strip g h.ne3 P (b.pullback r _ _) one
  refine ⟨t,ot,ng,?_⟩
  rintro (⟨p,q,hp,pq,hq⟩|⟨p,q,hp,pq,hq⟩|⟨p,q,hp,pq,_⟩)
  · exact ok _ hp ⟨q,pq,near _ hq ⟨_,r.link_sym pq,(b.hit_own hp).trans ot⟩⟩
  · exact he.elim (fun f => (f.1 _ hp).1 ⟨_,pq⟩)
      (fun f => f p (.inl hp) ⟨_,pq,(b.near_own hq).trans ot⟩)
  exact (h.quiet r ((b.hit_own hp).trans ot)).2 ⟨_,pq⟩

end Gap
end Selection.Board
end

/- 81. Selection/Jump.lean -/
section
/-! When the second cycle is isolated, choose jointly on the two
cycles. Four consecutive usable positions suffice on a long partner. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {g x y e z : V} {d : C}

theorem jump (r : b.Rules) (l : b.Linked z) (nf : ¬ b.Five (b.own z)) (y : V) :
    ∃ t, b.own t = b.own z ∧ ¬ b.Near t z ∧
      ∀ p, b.Hit t p → ¬ b.link p y := by
  let f := fun i => walk b.next i z
  have long := r.len3 (.inl l)
  have sep : ∀ i j : Nat, i ≤ 6 → j ≤ 6 → i ≠ j → f i ≠ f j :=
    fun i j hi hj ne eq => ne (b.short_inj rfl nf long hi hj eq)
  have low : ¬b.Near (f 2) z := by
    rintro ((k|k)|k|k)
    · exact sep 0 2 (by decide) (by decide) (by decide) k
    · exact sep 0 3 (by decide) (by decide) (by decide) k
    · have eq : b.prev (f 2) = f 1 := b.pn _
      exact sep 0 1 (by decide) (by decide) (by decide) (k.trans eq)
    exact sep 0 4 (by decide) (by decide) (by decide) k
  have high : ¬b.Near (f 4) z := by
    rintro ((k|k)|k|k)
    · exact sep 0 4 (by decide) (by decide) (by decide) k
    · exact sep 0 5 (by decide) (by decide) (by decide) k
    · have eq : b.prev (f 4) = f 3 := b.pn _
      exact sep 0 3 (by decide) (by decide) (by decide) (k.trans eq)
    exact sep 0 6 (by decide) (by decide) (by decide) k
  by_cases hit : ∃ p, b.Hit (f 2) p ∧ b.link p y
  · refine ⟨_,b.walk_own 4 z,high,?_⟩
    obtain ⟨p,hp,py⟩ := hit
    intro q hq qy
    have eq := r.link_fun (r.link_sym py) (r.link_sym qy)
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · exact sep 2 4 (by decide) (by decide) (by decide) eq
    · exact sep 2 5 (by decide) (by decide) (by decide) eq
    · exact sep 3 4 (by decide) (by decide) (by decide) eq
    exact sep 3 5 (by decide) (by decide) (by decide) eq
  exact ⟨_,b.walk_own 2 z,low,fun p hp py => hit ⟨p,hp,py⟩⟩

def Compatible (b : Board V C) (g : V) (d : C) :=
  ∃ s t, b.own s = b.own g ∧ b.own t = d ∧ ¬b.Hit s g ∧ ¬b.Conflict s t

theorem Gap.long_partner (h : b.Gap g d) (r : b.Rules) (nf : ¬b.Five d) :
    b.Compatible g d := by
  obtain ⟨z,l,oz⟩ := h.plus
  obtain ⟨t,ot,off,avoid⟩ := jump r (show b.Linked z from ⟨_,r.link_sym l⟩)
    (oz.symm ▸ nf) (b.next (b.next (b.next g)))
  have clean := h.flank (b.adj_next g)
  have one : g ≠ b.next g := (b.len1 _).symm
  have two : g ≠ b.next (b.next g) := (b.len2 _).symm
  refine ⟨b.next g,t,b.onext _,ot.trans oz,fun k => k.elim one two,?_⟩
  rintro (⟨p,q,hp,pq,hq⟩ | ⟨p,q,hp,pq,hq⟩ | ⟨p,q,hp,pq,_⟩)
  · rcases hp with rfl | rfl
    · exact clean.1 ⟨_,pq⟩
    exact off (r.link_fun pq l ▸ hq)
  · rcases hq with (rfl|rfl)|a|rfl
    · exact clean.1 ⟨_,r.link_sym pq⟩
    · exact off (.inl (r.link_fun l (r.link_sym pq) ▸ hp))
    · rw [b.pn] at a
      exact h.clean.1 ⟨_,a ▸ r.link_sym pq⟩
    exact avoid _ hp pq
  exact (h.quiet r ((b.hit_own hp).trans (b.onext _))).2 ⟨_,pq⟩

/-- The two linked pairs cannot be adjacent in both polygons. -/
def NoSquare (b : Board V C) :=
  ∀ ⦃x y u v⦄, b.link x u → b.link y v → b.Adj x y → ¬ b.Adj u v

def Isolated (b : Board V C) (c d : C) :=
  ∀ p, b.own p = c → (¬b.mark p ∧ ¬b.Shared p) ∧
    ∀ q, b.link p q → b.own q = d

theorem pent_cover (h : b.Five (b.own x)) (oy : b.own y = b.own x)
    (ne : x ≠ y) (adj : ¬b.Adj x y) (oz : b.own z = b.own x) :
    z = x ∨ z = y ∨ b.Adj x z ∨ b.Adj y z := by
  rcases h.all rfl oz with rfl|rfl|a|a|rfl
  · exact .inl rfl
  · exact .inr (.inr (.inl (b.adj_next _)))
  · subst z
    rcases h.all rfl oy with rfl|rfl|rfl|rfl|rfl
    · contradiction
    · exact False.elim (adj (b.adj_next _))
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inr (b.adj_sym h.adj)))
    exact False.elim (adj (b.adj_sym (b.adj_prev _)))
  · subst z
    rcases h.all rfl oy with rfl|rfl|rfl|rfl|rfl
    · contradiction
    · exact False.elim (adj (b.adj_next _))
    · exact .inr (.inr (.inr h.adj))
    · exact .inr (.inl rfl)
    exact False.elim (adj (b.adj_sym (b.adj_prev _)))
  exact .inr (.inr (.inl (b.adj_sym (b.adj_prev _))))

theorem Gap.isolated (h : b.Gap g d) (r : b.Rules) : b.Isolated (b.own g) d :=
  fun _ op => ⟨h.quiet r op,fun _ => h.targets r op⟩

theorem Gap.pentagon (h : b.Gap g d) (r : b.Rules) (sq : b.NoSquare)
    (a : b.Five (b.own g)) (k : b.Five d) : b.Isolated d (b.own g) := by
  obtain ⟨u,pu,ou⟩ := h.plus
  obtain ⟨v,qv,ov⟩ := h.minus
  have no := sq pu qv a.adj
  have ne : u ≠ v := by
    rintro rfl
    exact b.adj_diff a.adj (r.link_fun (r.link_sym pu) (r.link_sym qv))
  intro p op
  have loc : b.LinkTo p (b.own g) ∨ ∃ z, b.Adj z p ∧ b.LinkTo z (b.own g) := by
    have cu : b.LinkTo u (b.own g) := ⟨_,r.link_sym pu,by simp⟩
    have cv : b.LinkTo v (b.own g) := ⟨_,r.link_sym qv,by simp⟩
    rcases pent_cover (ou.symm ▸ k) (ov.trans ou.symm) ne no (op.trans ou.symm)
        with rfl|rfl|adj|adj
    · exact .inl cu
    · exact .inl cv
    · exact .inr ⟨_,adj,cu⟩
    exact .inr ⟨_,adj,cv⟩
  rcases loc with l|⟨z,adj,l⟩
  · refine ⟨⟨fun m => r.mark_free m l.linked,fun s => (r.shared_free s).1 l.linked⟩,?_⟩
    obtain ⟨t,pt,ot⟩ := l
    exact fun _ pq => (congrArg _ (r.link_fun pq pt)).trans ot
  · refine ⟨⟨fun m => (r.mark_adj (b.adj_sym adj) m).1 l.linked,r.link_adj adj l.linked⟩,?_⟩
    obtain ⟨t,zt,ot⟩ := l
    exact fun _ pq => (r.target (.inl adj) zt pq).symm.trans ot

theorem Gap.dense (h : b.Gap g d) (r : b.Rules) (de : b.Dense d) : b.Isolated d (b.own g) := by
  obtain ⟨_,quiet,c,_,all⟩ := b.dense_info r de
  obtain ⟨u,pu,ou⟩ := h.plus
  have eq : b.own g = c := by simpa using all _ _ ou (r.link_sym pu)
  exact fun p op => ⟨(quiet p op).symm,fun q pq => (all _ _ op pq).trans eq.symm⟩

end Selection.Board
end

/- 82. Selection/Resolve.lean -/
section
/-! Glue the replacement choices. Only a five-position partner and a
single restricted gap can still require the local coloring argument. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {g x y e t : V} {c d : C} {ban : V → Prop}

theorem not_aside_link (r : b.Rules) (l : b.link x y)
    (a : ¬b.SetAside (b.own x)) : ¬b.SetAside (b.own y) := by
  rintro ⟨hd,d,⟨p,q,op,oq,pq⟩,de⟩
  obtain ⟨_,_,u,_,all⟩ := b.dense_info r hd
  have eq := (all _ _ rfl (r.link_sym l)).trans ((all _ _ op pq).symm.trans oq)
  exact a ⟨eq.symm ▸ de,_,⟨_,_,rfl,rfl,l⟩,hd⟩

theorem together (r : b.Rules) {f : C → V}
    (ok : ∀ c, ¬b.SetAside c → b.own (f c) = c ∧ b.Clear (f c))
    (safe : ∀ c d, ¬b.SetAside c → ¬b.SetAside d → ¬b.Conflict (f c) (f d)) :
    b.Solution f := by
  refine ⟨ok,?_⟩
  intro c hc
  constructor
  · intro x y hit link near
    have eq := (b.hit_own hit).trans (ok _ hc).1
    exact safe _ _ hc (not_aside_link r link (eq.symm ▸ hc)) (.inl ⟨_,_,hit,link,near⟩)
  intro x y hit meet hy
  have ns : ¬b.SetAside (b.own y) :=
    fun set => ((b.dense_info r set.1).2.1 _ rfl).1 ⟨_,r.meet_sym meet⟩
  exact safe _ _ hc ns (.inr (.inr ⟨_,_,hit,meet,hy⟩))

theorem Isolated.conflict (h : b.Isolated c d) (r : b.Rules) (oe : b.own e = c)
    (k : b.Conflict e t) : b.own t = d := by
  rcases k with ⟨x,y,hx,xy,hy⟩ | ⟨x,y,hx,xy,hy⟩ | ⟨x,y,hx,xy,_⟩
  · exact (b.near_own hy).symm.trans ((h _ ((b.hit_own hx).trans oe)).2 _ xy)
  · exact (b.hit_own hx).symm.trans ((h _ ((b.near_own hy).trans oe)).2 _ (r.link_sym xy))
  exact False.elim ((h _ ((b.hit_own hx).trans oe)).1.2 ⟨_,xy⟩)

theorem Isolated.clear (h : b.Isolated c d) (oe : b.own e = c) : b.Clear e :=
  fun _ hp => (h _ ((b.hit_own hp).trans oe)).1.1

namespace Gap
variable (h : b.Gap g d) (r : b.Rules) (o : b.Outside ban) (bg : ban g)
include h r o bg

theorem adjust {f : C → V} (sol : b.Solution f)
    (avoid : ∀ c, ¬b.SetAside c → c ≠ b.own g → b.Avoids ban (f c))
    {s t : V} (os : b.own s = b.own g) (ot : b.own t = d)
    (skip : ¬b.Hit s g) (safe : ¬b.Conflict s t)
    (other : t = f d ∨ b.Isolated d (b.own g)) : b.Resolved ban := by
  classical
  let c := b.own g
  have ne : c ≠ d := h.different r
  let F := fun i => if i = c then s else if i = d then t else f i
  have fs : F c = s := if_pos rfl
  have ft : F d = t := by simp [F,ne.symm]
  have fix : ∀ i, i ≠ c → i ≠ d → F i = f i := by
    intro i a v
    simp [F,a,v]
  have correct : ∀ i, ¬b.SetAside i → b.own (F i) = i ∧ b.Clear (F i) := by
    intro i wi
    by_cases a : i = c
    · rw [a,fs]
      exact ⟨os,(h.isolated r).clear os⟩
    by_cases v : i = d
    · subst i
      rw [ft]
      exact ⟨ot,other.elim (fun eq => eq.symm ▸ (sol.correct _ wi).2) (fun iso => iso.clear ot)⟩
    rw [fix i a v]
    exact sol.correct _ wi
  have change : ∀ i j, ¬b.SetAside j → b.Conflict (F i) (F j) → F i = f i := by
    intro i j wj k
    by_cases a : i = c
    · subst i
      rw [fs] at k
      have eq := (correct _ wj).1.symm.trans ((h.isolated r).conflict r os k)
      rw [eq,ft] at k
      exact False.elim (safe k)
    by_cases v : i = d
    · subst i
      rw [ft] at k ⊢
      rcases other with eq|iso
      · exact eq
      have eq := (correct _ wj).1.symm.trans (iso.conflict r ot k)
      rw [eq,fs] at k
      exact False.elim (safe (b.conflict_sym r k))
    exact fix i a v
  refine ⟨F,together r correct ?_,?_⟩
  · intro i j wi wj k
    apply sol.no_conflict wi wj
    rwa [←change i j wj k,←change j i wi (b.conflict_sym r k)]
  intro i wi
  by_cases a : i = c
  · rw [a,fs]
    exact o.alone bg os skip
  by_cases v : i = d
  · subst i
    rw [ft]
    obtain ⟨q,l,oq⟩ := h.plus
    intro p hit bp
    have op := (b.hit_own hit).trans ot
    have eq := o.unique bp bg
      ((congrArg b.rank (op.trans oq.symm)).trans ((r.link_top (r.link_sym l)).trans (h.top r).symm))
    exact ne ((congrArg b.own eq).symm.trans op)
  rw [fix i a v]
  exact avoid i wi a

theorem paired (iso : b.Isolated d (b.own g)) (ok : b.Compatible g d) :
    b.Resolved ban := by
  obtain ⟨s,t,os,ot,skip,safe⟩ := ok
  let rest := fun p => ban p ∧ p ≠ g
  have small : b.Outside rest :=
    ⟨fun h => o.clean h.1,fun h => o.next h.1,fun u v => o.unique u.1 v.1⟩
  obtain ⟨A⟩ := b.arrows r
  have fine : ∀ c, b.Forced c → b.Avoids rest (A.first c) := by
    intro c fc p hp bad
    have top := (congrArg b.rank ((b.hit_own hp).trans (A.early _ fc).own)).trans (b.forced_top r fc)
    exact bad.2 (o.unique bad.1 bg (top.trans (h.top r).symm))
  obtain ⟨f,sol,avoid⟩ := small.solve r A fine
  apply h.adjust r o bg sol _ os ot skip safe (.inr iso)
  intro c wc diff p hit bp
  have op := (b.hit_own hit).trans (sol.correct _ wc).1
  exact avoid _ wc _ hit ⟨bp,fun eq => diff (op.symm.trans (congrArg _ eq))⟩

end Gap

theorem Outside.result (o : b.Outside ban) (r : b.Rules) (sq : b.NoSquare) :
    b.Resolved ban ∨ ∃ g d, ban g ∧ b.Gap g d ∧ b.Isolated d (b.own g) ∧
      b.Five d ∧ ¬b.Compatible g d := by
  apply otherwise
  intro fail
  rcases o.reduce r with ok|⟨g,d,bg,h⟩
  · contradiction
  have iso : b.Isolated d (b.own g) := by
    by_cases de : b.Dense d
    · exact h.dense r de
    by_cases five : b.Five (b.own g) ∧ b.Five d
    · exact h.pentagon r sq five.1 five.2
    obtain ⟨f,sol,avoid,partner⟩ := h.interim r de (fun a b => five ⟨a,b⟩) o bg
    obtain ⟨t,ot,skip,safe⟩ := h.attach r _ partner
    exact False.elim (fail (h.adjust r o bg sol avoid ot (sol.correct d (b.not_aside de)).1
      skip safe (.inl rfl)))
  have stuck : ¬b.Compatible g d := fun ok => fail (h.paired r o bg iso ok)
  exact ⟨g,d,bg,h,iso,Classical.byContradiction (fun k => stuck (h.long_partner r k)),stuck⟩

end Selection.Board
end

/- 83. Network/GapShape.lean -/
section
/-! From the abstract selection failure to a numbered, induced graph. -/
namespace Network.Net.Family
open Packing.Local Packing.Gaps

variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {g : A.Slot} {d : C} {ban : A.Slot → Prop}

theorem Long.square (L : A.Long) : L.layout.NoSquare := by
  intro p q u v pu qv a b
  have s := L.adj a
  have t := L.adj b
  exact no_square pu.1 (L.link_arm pu) (s.1.symm ▸ L.link_arm qv) s.2 t.2

theorem Long.panel_at (L : A.Long) (hi : A.High)
    (h : (L.layout.omitAt ban).Gap g d)
    (iso : (L.layout.omitAt ban).Isolated d g.1) :
    ∃ (K : Panel L) (F : K.Numbering), K.b = d ∧ F.I.slot 0 = g ∧ F.linked 2 0 := by
  let B := L.layout.omitAt ban
  have r : B.Rules := Selection.Board.omit_rules (L.rules hi) ban
  obtain ⟨u,l,ou⟩ := h.plus
  change u.1 = d at ou
  change L.layout.link (A.next (A.next g)) u at l
  have ip : A.Interacts g.1 := ⟨_,_,.inl (L.direct (p := A.next (A.next g)) l)⟩
  have iq : A.Interacts u.1 := ⟨_,_,.inl (L.direct (L.link_rev l))⟩
  have color : ∀ {k : C}, k = g.1 ∨ k = d → A.hue k = Hue.X := by
    rintro k (rfl|rfl)
    · exact Hue.inj (r.link_top (x := A.next (A.next g)) l)
    rw [←ou]
    exact Hue.inj (r.link_top (x := u) (r.link_sym l))
  have clear : ∀ {p : A.Slot}, p.1 = g.1 ∨ p.1 = d → ¬L.layout.mark p := by
    intro p hp
    exact hp.elim (fun op => (h.quiet r op).1) (fun op => (iso p op).1.1)
  let K : Panel L := ⟨hi,g.1,d,h.different r,L _ ip,L d (ou ▸ iq),
    fun a => h.targets r a,fun {p q} op => (iso p op).2 q,color,clear⟩
  have right : ∃ J : A.Index d, J.slot 0 = u := by
    obtain ⟨k,i⟩ := u
    change k = d at ou
    subst k
    exact ⟨⟨i⟩,rfl⟩
  obtain ⟨J,eq⟩ := right
  let I : A.Index g.1 := ⟨g.2⟩
  refine ⟨K,⟨I,J⟩,rfl,rfl,?_⟩
  change L.layout.link (I.slot 2) (J.slot 0)
  rw [eq]
  exact l

namespace Panel.Numbering
variable {K : Panel L} (F : K.Numbering)

theorem five (F : K.Numbering) (h : L.layout.Five K.b) : K.m = 5 := by
  have eq : F.J.slot 5 = F.J.slot 0 := h (F.J.slot 0) rfl
  have hn := K.m5
  by_cases lt : 5 < K.m
  · have := F.J.inj lt K.mpos eq
    contradiction
  omega

theorem blank {i : Nat} (h : ¬L.layout.Linked (F.I.slot i)) : F.code i = 0 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,l,_⟩ := F.read no
  exact h ⟨_,l⟩

theorem pattern (h : (L.layout.omitAt ban).Gap (F.I.slot 0) K.b)
    (origin : F.linked 2 0) (hm : K.m = 5)
    (bad : ¬(L.layout.omitAt ban).Compatible (F.I.slot 0) K.b) :
    Pattern K.n F.code := by
  have hn := K.n5
  have endPos : A.next (F.I.slot (K.n-1)) = F.I.slot 0 := by
    rw [←F.I.succ,show K.n-1+1=K.n by omega]
    exact F.I.period 0
  refine ⟨hn,?_,⟨F.blank h.clean.1,F.blank (h.flank (.inl rfl)).1,F.write K.mpos origin⟩,
    F.blank (h.flank (.inr endPos)).1,F.wrap 0,fun i => hm ▸ F.bound i,fun _ _ => F.unique,?_,?_⟩
  · obtain ⟨k,hk⟩ := (A.ring K.a).odd
    change K.n = 2*k+1 at hk
    omega
  · intro i lo hi
    rw [←hm]
    apply F.join
    rcases h.cover (F.I.slot i) rfl with eq|l|eq|l
    · have := F.I.inj (by omega : i < K.n) K.npos eq
      omega
    · exact .inl l.linked
    · have := F.I.inj hi K.npos eq
      omega
    exact .inr l.linked
  intro i hi
  rw [←hm]
  apply F.window
  intro j
  apply Classical.byContradiction
  intro ok
  apply bad
  refine ⟨F.I.slot (i+1),F.J.slot j,rfl,rfl,?_,?_⟩
  · rintro (eq|eq)
    · have := F.I.inj K.npos (by omega : i+1 < K.n) eq
      omega
    have := F.I.inj K.npos (by omega : i+2 < K.n) eq
    omega
  · rintro (c|c|⟨p,q,hp,pq,hq⟩)
    · exact ok (.inl c)
    · exact ok (.inr (.inl c))
    exact ok (.inr (.inr ⟨p,q,hp,pq.1,hq⟩))

theorem consecutive {i j : Nat} (h : F.chord i j) : i+1 ≠ j := by
  rintro rfl
  have eq : A.next (F.pos i) = F.pos (i+1) := by
    by_cases hi : i < K.n
    · rw [F.left hi,F.left ((F.eq_side h.2.2.1).mp hi),F.I.succ]
    simp only [pos,if_neg hi,if_neg (show ¬i+1 < K.n by omega),
      show i+1-K.n=i-K.n+1 by omega,F.J.succ]
  apply h.arm.not_side
  unfold vertex
  rw [←eq]
  exact A.on_side _

end Panel.Numbering
end Network.Net.Family
end

/- 84. Network/GapEnd.lean -/
section
/-! Close the exceptional gap in the selection proof by a genuine
improvement in the host graph, with one of the two interior holes saved. -/
namespace Network.Net.Family
open Packing.Gaps Packing.Local

variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {M : Catalog E} {x : V} {e : E} {g : A.Slot} {d : C} {ban : A.Slot → Prop}

theorem Panel.paid (K : Panel L) (mf : G.Minimum M S.f) : G.Paid M K.area S.f := by
  obtain ⟨x,_,j⟩ := S.ends (S.uncolored K.a)
  exact ⟨⟨mf,K.common A.initial,S.hole K.a,S.hole K.b,fun eq => K.ne (S.injective eq),
    K.interior K.first (A.runs _).has,K.interior K.second (A.runs _).has,
    S.uncolored _,S.uncolored _,x,j.left⟩⟩

namespace Panel.Numbering
variable {K : Panel L} (F : K.Numbering)

theorem strict_chords (off : A.Outside (A.out (F.I.slot 0))) {ch : Graph}
    (cords : ∀ a, a ∈ ch ↔ F.isChord a) : possible ch = true := by
  apply List.all_eq_true.mpr
  intro e he
  have t := (cords e).mp he
  have nonzero : e.1 ≠ 0 := by
    intro eq
    have m := t.2.2.2.2
    rw [eq,F.left K.npos] at m
    apply off (F.pos e.2).1
    rw [m]
    exact A.on_node _
  simp [nonzero,F.consecutive t.2]

theorem impossible (mf : G.Minimum M S.f) (pe : G.Pendant x e) (off : A.Outside x)
    (at0 : A.out (F.I.slot 0) = x)
    (h : (L.layout.omitAt ban).Gap (F.I.slot 0) K.b) (origin : F.linked 2 0)
    (five : L.layout.Five K.b)
    (bad : ¬(L.layout.omitAt ban).Compatible (F.I.slot 0) K.b) : False := by
  have hm := F.five five
  have hw : F.word ∈ words := (F.pattern h origin hm bad).words_mem
  obtain ⟨ch,match',D,ex,verts,cords⟩ := F.chart_with
  have possible := F.strict_chords (at0.symm ▸ off) cords
  have ans : Answers (F.word.length+K.m) (base K.m F.word ++ ch)
      (unused (F.word.length+K.m) (base K.m F.word ++ ch)) := by
    rw [hm] at match' ⊢
    exact certified hw match' possible
  have out : ¬K.area x := by
    rintro ⟨p,_,eq⟩
    exact off _ (eq ▸ A.on_node p)
  have adj : G.Adj (D.v 0) x := by
    rw [verts,vertex,F.left K.npos,←at0]
    exact (A.on_arm _).adj
  obtain ⟨b,col⟩ := pe.ordinary S
  exact Chart.improve (K.paid mf) ex ans (by have := K.mpos; omega) adj out pe col

end Panel.Numbering

theorem Long.no_gap (L : A.Long) (hi : A.High) (mf : G.Minimum M S.f) (pe : G.Pendant x e)
    (off : A.Outside x) (at0 : A.out g = x)
    (h : (L.layout.omitAt ban).Gap g d)
    (iso : (L.layout.omitAt ban).Isolated d g.1) (five : L.layout.Five d)
    (bad : ¬(L.layout.omitAt ban).Compatible g d) : False := by
  obtain ⟨K,F,rfl,rfl,l⟩ := L.panel_at hi h iso
  exact F.impossible mf pe off at0 h l five bad

#print axioms Long.no_gap
end Network.Net.Family
end

/- 85. Selection/Mark.lean -/
section
/-! The additional local information available when the specified vertex
is a mark. The two positions next to it take the place of that mark in
the unavailable set on its cycle. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C}

structure RootMark (b : Board V C) (x : V) : Prop where
  mark : b.mark x
  low : b.rk x = 0
  long : b.next (b.next (b.next x)) ≠ x
  clear : ∀ p q z, b.Two x p → b.meet p q → b.Two q z → ¬b.mark z ∧ ¬b.Linked z
  six : ∀ p q u v, b.Adj p q → b.Adj u v → b.meet p u → ¬b.meet q v

namespace RootMark
variable {x y p q e : V} (m : b.RootMark x) (r : b.Rules) (P : b.Policy) (R : b.Requests)

include m r
theorem low_free : ¬b.Dense (b.own x) ∧ ¬b.Forced (b.own x) ∧ ¬b.Defer (b.own x) := by
  have z : b.rank (b.own x) = 0 := m.low
  refine ⟨fun d => (by decide : (0:Nat) ≠ 2) (z.symm.trans (b.dense_info r d).1),
    fun f => (by decide : (0:Nat) ≠ 2) (z.symm.trans (b.forced_top r f)),?_⟩
  rintro ⟨_,_,t,ot,⟨v,_,lt⟩,_⟩
  simp [rk,ot,z] at lt

theorem no_block (two : b.Two x p) : ¬P.Block p := by
  rintro ⟨c,sp⟩
  obtain ⟨live,h,_⟩ := P.usage r sp
  have t := m.clear _ _ _ two h (b.focus_two _)
  rcases (P.witness c sp.1 live).witness live with ⟨a,_⟩|⟨u,a,_⟩
  · exact t.1 a
  · exact t.2 ⟨u,a⟩

theorem quiet (near : b.Adj x p) (adj : b.Adj p y) : ¬ (P.Avoid y ∧ y ≠ x) ∧ ¬ b.Adj x y := by
  constructor
  · rintro ⟨h,ne⟩
    have eq := Ne.symm ne
    have two : b.Two x y := by
      rcases near with rfl|rfl <;> rcases adj with h|h
      · exact .inl h
      · exact False.elim (eq (b.next_inj h).symm)
      · exact False.elim (eq h)
      · exact .inr (congrArg _ h)
    have nd : ¬ b.Down y := by
      rintro ⟨v,_,lt⟩
      have oy := (b.adj_own near).trans (b.adj_own adj)
      have ry : b.rk y = 0 := (congrArg b.rank oy.symm).trans m.low
      omega
    exact m.no_block r P two (((h.resolve_right (r.mark_two two m.mark).2).resolve_left (r.mark_two two m.mark).1).resolve_left nd)
  · intro around
    have ne := b.adj_diff adj
    have xp := b.adj_diff near
    have xy := b.adj_diff around
    have long := m.long
    rcases near with a|a <;> rcases adj with h|h <;> rcases around with k|k
    all_goals grind [next_inj]

theorem independent : b.Independent (b.own x) (fun p => (P.Avoid p ∧ p ≠ x) ∨ b.Adj x p) := by
  intro p q op adj a d
  by_cases hp : b.Adj x p
  · exact not_or.mpr (m.quiet r P hp adj) d
  by_cases hq : b.Adj x q
  · exact not_or.mpr (m.quiet r P hq (b.adj_sym adj)) a
  obtain ⟨s,nf,nd⟩ := m.low_free r
  exact P.ind_avoid r s nf nd op adj (a.resolve_right hp).1 (d.resolve_right hq).1

theorem left (ban : R.Ban e) (a : b.Adj x (b.prev e)) : b.next (b.next x) = e := by
  rcases a with left|right
  · exact (congrArg b.next left).trans (b.np _)
  have eq : e = x := (b.np _).symm.trans right
  obtain ⟨_,_,h,_⟩ := R.ends ban
  obtain ⟨u,t,_⟩ := h.2.1
  exact False.elim ((r.shared_free ⟨u,t⟩).2 (eq.symm ▸ m.mark))

theorem right (ban : R.Ban e) (a : b.Adj x (b.next (b.next e))) :
    b.next (b.next (b.next e)) = x := by
  rcases a with left|right
  · have eq : x = b.next e := b.next_inj left
    obtain ⟨_,_,_,h,_⟩ := R.ends ban
    obtain ⟨u,t,_⟩ := h.2.1
    exact False.elim ((r.shared_free ⟨u,t⟩).2 (eq ▸ m.mark))
  exact right

/-- If both flanks abut the mark then the only possible shared
positions are the two endpoints, contradicting the six-cycle rule. -/
theorem not_both (ban : R.Ban e) (a : b.Adj x (b.prev e))
    (d : b.Adj x (b.next (b.next e))) : False := by
  have left := m.left r R ban a
  have right := m.right r R ban d
  obtain ⟨c,_,first,_,_⟩ := R.ends ban
  obtain ⟨u,v,ue,uv,w,vw⟩ := first.2.2.2
  have ou := first.2.2.1 _ (r.meet_sym ue)
  have below : b.rk e < b.rk u := by simpa [rk,ou] using first.1
  have oe := r.adj_down uv ue vw below
  let within := fun t => t = x ∨ t = b.next x ∨ t = e ∨
    t = b.next e ∨ t = b.next (b.next e)
  have orbit : within w := by
    apply b.forward within oe (by simp [within])
    rintro t _ (rfl|rfl|rfl|rfl|rfl) <;> simp [within,left,right]
  have sh : b.Shared w := ⟨_,r.meet_sym vw⟩
  rcases orbit with eq|eq|eq|eq|eq
  · exact (r.shared_free sh).2 (eq.symm ▸ m.mark)
  · exact (r.mark_adj (b.adj_next _) m.mark).2.2 (eq ▸ sh)
  · have eq' := b.meet_uniq r (r.meet_sym ue) (eq ▸ r.meet_sym vw : b.meet e v)
      (congrArg b.rank (b.adj_own uv))
    exact b.adj_diff uv eq'
  · exact m.six u v _ _ uv (b.adj_next _) ue (eq ▸ vw)
  · exact (r.mark_adj (.inr right) m.mark).2.2 (eq ▸ sh)

end RootMark
end Selection.Board
end

/- 86. Selection/Marked.lean -/
section
/-! Solve the choices on the marked cycle and use the resulting policy
for the remaining cycles. -/
namespace Selection.Board.RootMark
variable {V C : Type} {b : Board V C} {x e : V}
    (m : b.RootMark x) (r : b.Rules) (P : b.Policy) (R : b.Requests)

include m r

theorem ok {p : V} (op : b.own p = b.own x) (shared : b.Shared p) (nb : ¬P.Block p) :
    ¬ ((P.Avoid p ∧ p ≠ x) ∨ b.Adj x p) := by
  rintro (⟨((link|down|used)|mk),_⟩|adj)
  · exact (r.shared_free shared).1 link
  · obtain ⟨v,_,lt⟩ := down
    have h := (congrArg b.rank op).trans m.low
    exact Nat.not_lt_zero _ (h ▸ lt : b.rk v < 0)
  · exact nb used
  · exact (r.shared_free shared).2 mk
  exact (r.mark_adj adj m.mark).2.2 shared

theorem fit :
    ∃ (Q : b.Policy) (e : V), b.own e = b.own x ∧ ¬R.Ban e ∧
      ∀ t, b.Hit e t → ¬((Q.Avoid t ∧ t ≠ x) ∨ b.Adj x t) := by
  obtain ⟨A⟩ := b.arrows r
  obtain ⟨P,aim,_⟩ := A.policy_choice r
  apply Classical.byContradiction
  intro fail
  have flanks : ∀ e, b.own e = b.own x → R.Ban e →
      ((P.Avoid (b.prev e) ∧ b.prev e ≠ x) ∨ b.Adj x (b.prev e)) →
      ((P.Avoid (b.next (b.next e)) ∧ b.next (b.next e) ≠ x) ∨ b.Adj x (b.next (b.next e))) → False := by
    intro e oe ban left right
    obtain ⟨c,de,a,d,_⟩ := R.ends ban
    rcases left with l|l
    · have block := P.ban_left r ban l.1
      obtain ⟨Q,n1,n2⟩ := A.unblock r aim (b.adj_prev e) block de a
      have ex : b.Shared e := by obtain ⟨u,t,_⟩ := a.2.1; exact ⟨u,t⟩
      have sh : b.Shared (b.prev e) := (P.bad_shared
          (l.1.resolve_right (fun mk => (r.mark_adj (b.adj_prev e) mk).2.2 ex))).resolve_left
        (fun t => r.link_adj (b.adj_prev e) t ex)
      have op := (b.oprev e).trans oe
      refine fail ⟨Q,_,op,fun h => R.matching h (by simpa using ban),?_⟩
      rintro t (rfl|rfl)
      · exact m.ok r Q op sh n1
      simpa using m.ok r Q oe ex n2
    · rcases right with a'|a'
      · have block := P.ban_right r ban a'.1
        have adj := b.adj_sym (b.adj_next (b.next e))
        obtain ⟨Q,n1,n2⟩ := A.unblock r aim adj block de d
        have ex : b.Shared (b.next e) := by obtain ⟨u,t,_⟩ := d.2.1; exact ⟨u,t⟩
        have sh : b.Shared (b.next (b.next e)) := (P.bad_shared
            (a'.1.resolve_right (fun mk => (r.mark_adj adj mk).2.2 ex))).resolve_left
          (fun t => r.link_adj adj t ex)
        have on' := (b.onext e).trans oe
        refine fail ⟨Q,_,on',R.matching ban,?_⟩
        rintro t (rfl|rfl)
        · exact m.ok r Q on' ex n2
        exact m.ok r Q ((b.onext _).trans on') sh n1
      exact m.not_both r R ban l a'
  obtain ⟨e,oe,free,nb⟩ := b.free_edge (b.own x) _ R.Ban (m.independent r P)
    (fun _ _ => R.matching) flanks
  exact fail ⟨P,e,oe,nb,free⟩

theorem solution :
    ∃ f, b.Solution f ∧ b.Avoids (b.Adj x) (f (b.own x)) := by
  obtain ⟨R⟩ := b.requests r
  obtain ⟨P,e,oe,nb,free⟩ := m.fit r R
  obtain ⟨s,nf,nd⟩ := m.low_free r
  have limits : P.Limits R (b.Avoids (b.Adj x)) := by
    refine ⟨?_,?_,?_⟩
    · intro d fd p hp adj
      have od := (b.adj_own adj).trans ((b.hit_own hp).trans (P.own _ fd))
      exact nf (od.symm ▸ fd)
    · intro t de _ p hp adj
      have ot := (b.adj_own adj).trans (b.hit_own hp)
      exact nd (ot.symm ▸ de)
    intro d sd fd dd
    by_cases eq : d = b.own x
    · subst d
      refine ⟨e,oe,?_,nb,fun _ h t => free _ h (.inr t)⟩
      intro t ht bad
      by_cases root : t = x
      case neg => exact free _ ht (.inl ⟨bad,root⟩)
      rcases ht with h|h
      · have ex := h.symm.trans root
        exact free _ (b.right e) (.inr (.inl (congrArg b.next ex.symm)))
      · have ex := h.symm.trans root
        exact free _ (b.left e) (.inr (.inr ex))
    obtain ⟨t,ot,av,n⟩ := P.available R r sd fd dd
    exact ⟨t,ot,av,n,fun p hp adj =>
      eq (ot.symm.trans ((b.hit_own hp).symm.trans (b.adj_own adj).symm))⟩
  obtain ⟨f,sol,works⟩ := limits.solve r
  exact ⟨f,sol,works _ s⟩

#print axioms solution
end Selection.Board.RootMark
end

/- 87. Network/RootLayout.lean -/
section
/-! The two outcomes of rank maximization with prescribed colors yield safe
choices at the root, or an impossible gap. -/
namespace Network.Net

def Away {V E : Type} (G : Net V E) (x y : V) := y ≠ x ∧ ¬G.Adj y x

namespace Family
open Hue Selection
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {H : Catalog C} {M : Catalog E} {x : V} {e : E} {p q : A.Slot}

namespace Long
variable (L : A.Long)

theorem six (u v y z : A.Slot) (adj : L.layout.Adj u v) (adj' : L.layout.Adj y z)
    (a : L.layout.meet u y) (b : L.layout.meet v z) : False := by
  obtain ⟨uv,s⟩ := L.adj adj
  obtain ⟨yz,t⟩ := L.adj adj'
  have f : (A.ring y.1).Arm (A.node y) (A.out u) := a.2.symm ▸ A.on_arm y
  have j : (A.ring z.1).Arm (A.node z) (A.out v) := b.2.symm ▸ A.on_arm z
  exact six_cycle s t (A.on_arm u) f (uv.symm ▸ A.on_arm v)
    (yz.symm ▸ j) (A.diff_cycle (A.on_arm u) f a.1)

theorem root_mark (pe : G.Pendant (A.node p) e)
    (low : A.hue p.1 = Z) (long : 5 ≤ (A.ring p.1).n) : L.layout.RootMark p := by
  obtain ⟨z,_,arm,leaf⟩ := pe.arm (A.on_node p)
  have m : L.layout.mark p := by change G.Leaf (A.out p); rw [(A.on_arm p).unique arm]; exact leaf
  refine ⟨m,congrArg rank low,?_,?_,L.six⟩
  · intro eq
    exact (A.ring p.1).nx3 long p.2 (eq_of_heq (Sigma.mk.inj eq).2)
  intro t u v a contact b
  obtain ⟨pt,xa⟩ := L.two a
  obtain ⟨uv,xb⟩ := L.two b
  have bad := (L.marked m).center_two xa (pt.symm ▸ A.on_arm t)
    (show (A.ring u.1).Arm (A.node u) (A.out t) from contact.2.symm ▸ A.on_arm u)
    contact.1 xb
  exact ⟨fun mv => bad.1 (uv.symm ▸ L.marked mv),
    fun ⟨w,l⟩ => bad.2 _ (uv.symm ▸ L.direct l)⟩

theorem marked_away (m : L.layout.RootMark p) (other : q ≠ p)
    (no : ¬L.layout.Adj p q) : G.Away (A.node p) (A.node q) := by
  refine ⟨fun eq => other (A.node_inj eq),?_⟩
  intro a
  rcases A.neighbors p a.rev with h|h|h
  · exact no (.inr (by rw [A.node_inj h]; exact A.np _))
  · exact no (.inl (A.node_inj h).symm)
  exact (A.on_arm q).not_leaf (h.symm ▸ m.mark)

theorem marked_case (hi : A.High) (pe : G.Pendant (A.node p) e)
    (low : A.hue p.1 = Z) (long : 5 ≤ (A.ring p.1).n) :
    (∀ (K : Duo L), ∀ y, K.area y → G.Away (A.node p) y) ∧
    ∃ f, L.layout.Solution f ∧ ∀ k, ¬L.layout.SetAside k →
      ∀ q, L.layout.Hit (f k) q → G.Away (A.node p) (A.node q) := by
  have m := L.root_mark pe low long
  constructor
  · rintro K _ ⟨q,h,rfl⟩
    have ne : p.1 ≠ q.1 := by
      intro eq
      have := K.hue h
      rw [←eq,low] at this
      contradiction
    exact L.marked_away m (fun eq => ne (congrArg Sigma.fst eq.symm))
      (fun eq => ne (L.adj eq).1)
  obtain ⟨f,sol,ok⟩ := m.solution (L.rules hi)
  refine ⟨f,sol,?_⟩
  intro k wk q hq
  apply L.marked_away m
  · rintro rfl
    exact (sol.correct _ wk).2 _ hq m.mark
  intro a
  have eq := L.layout.hit_own hq
  have own : L.layout.own p = k := (L.layout.adj_own a).trans (eq.trans (sol.correct _ wk).1)
  exact ok q (own.symm ▸ hq) a

theorem outside_case (hi : A.High) (mf : G.Minimum M S.f) (pe : G.Pendant x e)
    (off : A.Outside x)
    (near : ∀ k g y l, (A.ring k).Arm g x → (A.ring k).Side g y → ¬ A.Shared k y l) :
    (∀ (K : Duo L), ∀ y, K.area y → G.Away x y) ∧
    ∃ f, L.layout.Solution f ∧ ∀ k, ¬L.layout.SetAside k →
      ∀ q, L.layout.Hit (f k) q → G.Away x (A.node q) := by
  let ban := fun p : A.Slot => A.out p = x
  let b := L.layout.omitAt ban
  have arm : ∀ {p}, ban p → (A.ring p.1).Arm (A.node p) x :=
    fun {p} h => (show A.out p = x from h) ▸ A.on_arm p
  have o : b.Outside ban := by
    constructor
    · intro p bp
      change A.out p = x at bp
      refine ⟨?_,?_,fun ⟨_,u⟩ => u.2.1 bp⟩
      · rintro ⟨q,l⟩
        exact off _ ((l.2.symm.trans bp) ▸ A.on_node q)
      intro leaf
      have lx : G.Leaf x := bp ▸ (show G.Leaf (A.out p) from leaf)
      obtain ⟨z,j,l⟩ := pe.tip
      obtain ⟨d,k⟩ := (arm bp).adj
      have eq := lx _ _ k.right j.left
      subst d
      exact (A.on_arm p).not_leaf ((k.rev.unique j) ▸ l)
    · intro p q bp a
      obtain ⟨c,col⟩ := pe.ordinary S
      have r : A.Restricted x e c p.1 (A.node p) := ⟨pe,off,col,arm bp⟩
      obtain ⟨oq,s⟩ := L.adj a
      obtain ⟨nm,nl⟩ := r.plain s
      apply Board.omit_clean
      refine ⟨fun ⟨_,l⟩ => nl _ (oq.symm ▸ L.direct l),
        fun m => nm (oq.symm ▸ L.marked m),?_⟩
      exact fun ⟨_,l⟩ => near _ _ _ _ (arm bp) s (oq.symm ▸ L.shared l)
    intro p q bp bq eq
    apply Classical.byContradiction
    intro ne
    exact A.diff_type (arm bp) (arm bq) (fun eq => ne (A.node_inj eq)) (Hue.inj eq)
  have safe : ∀ p, ¬ban p → G.Away x (A.node p) := by
    intro p good
    refine ⟨fun eq => off _ (eq ▸ A.on_node p),?_⟩
    intro a
    rcases A.neighbors p a with eq|eq|eq
    · exact off _ (eq.symm ▸ A.on_node (A.prev p))
    · exact off _ (eq.symm ▸ A.on_node (A.next p))
    exact good eq.symm
  constructor
  · rintro K _ ⟨p,h,rfl⟩
    exact safe p (fun bp => o.sparse bp (K.dense h))
  rcases o.result (Board.omit_rules (L.rules hi) ban) L.square with ⟨f,sol,skip⟩|⟨g,d,bg,h,j,fi,no⟩
  · exact ⟨f,Board.restore_solution (L.rules hi) sol skip,fun k wk q hit => safe q (skip k wk q hit)⟩
  exact False.elim (L.no_gap hi mf pe off bg h j fi no)

theorem rooted_selection (hi : A.High) (mf : G.Minimum M S.f) (pe : G.Pendant x e)
    (big : ∀ k, (A.ring k).On x → 5 ≤ (A.ring k).n) (settled : A.Settled x) :
    (∀ (K : Duo L), ∀ y, K.area y → G.Away x y) ∧
    ∃ f, L.layout.Solution f ∧ ∀ k, ¬L.layout.SetAside k →
      ∀ q, L.layout.Hit (f k) q → G.Away x (A.node q) := by
  rcases settled with ⟨k,⟨i,rfl⟩,low⟩|⟨off,near⟩
  · exact L.marked_case (p := ⟨k,i⟩) hi pe low (big k ⟨i,rfl⟩)
  exact L.outside_case hi mf pe off near

#print axioms rooted_selection
end Long
end Family
end Network.Net
end

/- 88. Network/Combine.lean -/
section
/-!
Patching the isolated pairs. Among the minimum colorings with the
promised exterior conditions, minimize the number of defects that
are still too close to some other defect. A repair cannot create any
and removes at least two if any remain.
-/
namespace Network.Net
variable {V E C : Type} (G : Net V E) (f : Paint E)

def Bad (e : E) := f e = none ∧ ∃ d, f d = none ∧ e ≠ d ∧ ¬G.Far e d
noncomputable def badList (M : Catalog E) : List E := by
  classical exact M.all.filter fun e => decide (G.Bad f e)

variable {G f} {M : Catalog E} {e d : E} {x y : V} {h : Paint E}

theorem bad_mem : e ∈ G.badList f M ↔ G.Bad f e := by
  classical simp [badList,M.mem]

theorem clash (no : ¬G.Far e d) : ∃ x y, G.I x e ∧ G.I y d ∧ G.Close x y := by
  apply Classical.byContradiction
  exact fun h => no (fun a i b j p => h ⟨a,b,i,j,p⟩)

namespace Family
variable {S T : G.State C} {A : Family S} (L : A.Long)

structure Pending (M : Catalog E) (f : Paint E) : Prop where
  opt : G.Minimum M f
  pinned : G.Pinned S.f f
  safe : ∀ ⦃e⦄, f e = none → G.SafeEdge e
  pool : ∀ ⦃e x⦄, f e = none → G.I x e → ∃ k, (A.ring k).On x
  common : ∀ K : Duo L, G.Common K.area f
  remaining : ∀ ⦃e⦄, G.Bad f e → ∃ K : Duo L, G.Interior K.area e

variable {L}

theorem Pending.partner (p : Pending L M f) (K : Duo L) (t : G.Interior K.area e)
    (hd : f d = none) (no : ¬G.Far e d) : G.Interior K.area d := by
  obtain ⟨x,y,i,j,close⟩ := clash no
  obtain ⟨k,hy⟩ := p.pool hd j
  have iy := K.spread (t _ i) hy close
  exact Classical.byContradiction fun neg => by
    have u := p.common K iy j neg
    rw [hd] at u
    contradiction

theorem Long.pending (L : A.Long) (high : A.High) {f : Paint E} (mf : G.Minimum M f)
    (cost : M.cost S.f ≤ M.cost f) (idx : Catalog C)
    (pt : A.Prepared T)
    (safe : ∀ k, ¬L.layout.SetAside k → G.SafeEdge (T.hole k))
    (far : ∀ k l, k ≠ l → ¬L.layout.SetAside k → ¬L.layout.SetAside l →
      G.Far (T.hole k) (T.hole l)) : Pending L M T.f := by
  have size : M.cost T.f ≤ M.cost S.f := by
    have nd : (idx.all.map S.hole).Nodup :=
      List.Pairwise.map S.hole (fun _ _ h eq => h (S.injective eq)) idx.nodup
    have sub : idx.all.map S.hole ⊆ M.blanks S.f := by
      intro e h
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact M.blank.mpr (S.uncolored k)
    have sub' : M.blanks T.f ⊆ idx.all.map T.hole := by
      intro e h
      obtain ⟨k,hk⟩ := T.covers _ (M.blank.mp h)
      exact List.mem_map.mpr ⟨_,idx.mem k,hk⟩
    have le := (Lists.size nd sub).1
    have le' := (Lists.size (M.nodup_blanks _) sub').1
    rw [List.length_map] at le le'
    unfold Catalog.cost
    omega
  refine ⟨mf.same_cost T.proper (Nat.le_trans size cost),pt.pinned,?_,?_,fun K => K.common pt,?_⟩
  · intro e he
    obtain ⟨k,rfl⟩ := T.covers _ he
    by_cases work : L.layout.SetAside k
    · obtain ⟨K,h⟩ := L.duo high work
      exact fun _ i => K.site.good (K.interior h (pt.runs _).has _ i)
    exact safe _ work
  · intro e x he i
    obtain ⟨k,rfl⟩ := T.covers _ he
    exact ⟨k,(A.ring _).has_on (pt.runs _).has i⟩
  · rintro e ⟨he,d,hd,ne,no⟩
    obtain ⟨k,rfl⟩ := T.covers _ he
    obtain ⟨l,rfl⟩ := T.covers _ hd
    by_cases work : L.layout.SetAside k
    · obtain ⟨K,h⟩ := L.duo high work
      exact ⟨K,K.interior h (pt.runs _).has⟩
    have other : L.layout.SetAside l := Classical.byContradiction fun hn =>
      no (far k l (fun eq => ne (congrArg T.hole eq)) work hn)
    obtain ⟨K,h⟩ := L.duo high other
    obtain ⟨x,y,i,j,cl⟩ := clash no
    have t := K.spread (K.interior h (pt.runs _).has _ j) ((A.ring k).has_on (pt.runs _).has i) cl.rev
    have a : G.Interior K.area (T.hole k) := by
      apply Classical.byContradiction
      intro neg
      have u := K.common pt t i neg
      simp at u
    exact ⟨K,a⟩

theorem Long.start (L : A.Long) (high : A.High) {f : Paint E} (mf : G.Minimum M f)
    (cost : M.cost S.f ≤ M.cost f) (idx : Catalog C) :
    ∃ g, Pending L M g := by
  obtain ⟨T,pt,safe,far⟩ := L.selected high idx.all idx.mem
  exact ⟨_,L.pending high mf cost idx pt safe far⟩

namespace Pending
variable (p : Pending L M f) {K : Duo L}
include p

theorem after_bad (patch : G.Patch K.area f h 2) (bad : G.Bad h e) :
    ¬G.Interior K.area e ∧ G.Bad f e := by
  obtain ⟨he,d,hd,ne,no⟩ := bad
  by_cases t : G.Interior K.area e
  · by_cases r : G.Interior K.area d
    · exact False.elim (no (patch.far t he r hd ne))
    rw [patch.agree r] at hd
    exact False.elim (r (p.partner K t hd no))
  rw [patch.agree t] at he
  have r : ¬G.Interior K.area d := fun hd => t (p.partner K hd he (fun a => no a.rev))
  rw [patch.agree r] at hd
  exact ⟨t,he,d,hd,ne,no⟩

theorem repair (patch : G.Patch K.area f h 2) (bad : G.Bad f e)
    (t : G.Interior K.area e) : Pending L M h ∧
    (G.badList h M).length < (G.badList f M).length := by
  have bd := bad
  obtain ⟨he,d,hd,ne,no⟩ := bd
  have r := p.partner K t hd no
  have cost : M.cost h ≤ M.cost f := by
    suffices M.cost h + 2 ≤ M.cost f + 2 by omega
    refine patch.bound M [e,d] (by simp [ne]) ?_
    intro s hs
    simp at hs
    rcases hs with rfl|rfl <;> exact ⟨by assumption,by assumption⟩
  have pr := patch.proper_all (fun x _ => p.opt.1.atV x)
  have keep : G.Pinned f h := by
    intro x a ix leaf
    exact patch.agree (outer ix (fun r => (K.site.good r).1 leaf))
  refine ⟨⟨p.opt.same_cost pr cost,p.pinned.trans keep,?_,?_,?_,
    fun _ b => p.remaining (p.after_bad patch b).2⟩,?_⟩
  · intro a ha
    by_cases ra : G.Interior K.area a
    · exact patch.safe ra ha
    rw [patch.agree ra] at ha
    exact p.safe ha
  · intro a x ha ix
    by_cases ra : G.Interior K.area a
    · obtain ⟨q,_,rfl⟩ := ra _ ix
      exact ⟨_,A.on_node q⟩
    rw [patch.agree ra] at ha
    exact p.pool ha ix
  · intro J x a hx ix oa
    have outside : ¬G.Interior K.area a := by
      intro ra
      rw [K.identify J (ra _ ix) hx] at ra
      exact oa ra
    rw [patch.agree outside]
    exact p.common J hx ix oa
  · classical
    have nd : (G.badList h M).Nodup := M.nodup.sublist List.filter_sublist
    exact Lists.strict nd (fun _ u => bad_mem.mpr (p.after_bad patch (bad_mem.mp u)).2)
      (bad_mem.mpr bad) (fun u => (p.after_bad patch (bad_mem.mp u)).1 t)

end Pending

theorem Long.finish (L : A.Long) (high : A.High) (mf : G.Minimum M S.f) (idx : Catalog C)
    (all : ∀ K : Duo L, G.Patchable K.area) : G.Realized M S.f := by
  obtain ⟨u,pu⟩ := L.start high mf (Nat.le_refl _) idx
  obtain ⟨⟨g,pg⟩,best⟩ := minimize (fun v : {w // Pending L M w} =>
    (G.badList v.val M).length) ⟨u,pu⟩
  refine ⟨g,⟨pg.opt.1,?_⟩,pg.opt.2 _ mf.1,pg.pinned⟩
  intro e he x ix
  obtain ⟨a,b⟩ := pg.safe he x ix
  refine ⟨a,b,?_⟩
  intro d hd ne y iy close
  have bad : G.Bad g e := ⟨he,d,hd,ne,fun h => h _ ix _ iy close⟩
  obtain ⟨K,t⟩ := pg.remaining bad
  obtain ⟨h,patch⟩ := all K _ (pg.common K)
  obtain ⟨ph,smaller⟩ := pg.repair patch bad t
  exact Nat.not_le_of_lt smaller (best ⟨h,ph⟩)

#print axioms Long.finish
end Family
end Network.Net
end

/- 89. Network/RootFinish.lean -/
section
/-! After the rooted selection, any remaining dense-pair patch lies
entirely outside the closed neighborhood of the root. -/
namespace Network.Net
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S}
  {H : Catalog C} {M : Catalog E} {x : V} {e : E}

def Avoid (G : Net V E) (x : V) (f : Paint E) :=
  ∀ ⦃d⦄, f d = none → ∀ y, G.I y d → G.Away x y

def RootSolution (G : Net V E) (M : Catalog E) (x : V) (f : Paint E) :=
  ∃ g, G.Packing g ∧ G.Minimum M g ∧ G.Pinned f g ∧ G.Avoid x g

def RootReserved (G : Net V E) (M : Catalog E) (x : V) :=
  ∀ f, G.Minimum M f → G.RootSolution M x f

namespace Family.Long
variable (L : A.Long)

theorem finish_root (H : Catalog C) (high : A.High) (mf : G.Minimum M S.f) (pe : G.Pendant x e)
    (big : ∀ k, (A.ring k).On x → 5 ≤ (A.ring k).n) (settled : A.Settled x)
    (all : ∀ K : Duo L, (∀ y, K.area y → G.Away x y) → G.Patchable K.area) :
    G.RootSolution M x S.f := by
  obtain ⟨distant,f,sol,extra⟩ := L.rooted_selection high mf pe big settled
  have own : ∀ k, ¬L.layout.SetAside k → (f k).1 = k := fun k h => (sol.correct k h).1
  let F := fun k => A.arc (f k)
  have has : ∀ k, ¬L.layout.SetAside k → (A.ring k).Has (F k) := by
    intro k h
    have ha := A.has_arc (f k)
    rw [own k h] at ha
    exact ha
  obtain ⟨T,pt,done⟩ := A.place F _ has H.all
  have p : Pending L M T.f := by
    apply L.pending high mf (Nat.le_refl _) H pt
    · intro k wk
      rw [done k (H.mem k) wk]
      exact L.safe (sol.correct k wk).2
    intro k l ne wk wl
    rw [done k (H.mem k) wk,done l (H.mem l) wl]
    exact L.far (by rw [own k wk,own l wl]; exact ne) (sol.no_conflict wk wl)
  have away : G.Avoid x T.f := by
    intro d hd y iy
    obtain ⟨k,rfl⟩ := T.covers _ hd
    by_cases a : L.layout.SetAside k
    · obtain ⟨K,h⟩ := L.duo high a
      exact distant K y (K.interior h (pt.runs _).has _ iy)
    rw [done k (H.mem k) a] at iy
    obtain ⟨q,hq,rfl⟩ := L.hit (s := f k) iy
    exact extra _ a _ hq
  obtain ⟨⟨g,pg,ag⟩,best⟩ := minimize (fun v : {w // Pending L M w ∧ G.Avoid x w} =>
    (G.badList v.val M).length) ⟨T.f,p,away⟩
  refine ⟨g,⟨pg.opt.1,?_⟩,pg.opt,pg.pinned,ag⟩
  intro d hd y iy
  obtain ⟨a,b⟩ := pg.safe hd y iy
  refine ⟨a,b,?_⟩
  intro l hl ne z iz close
  have bad : G.Bad g d := ⟨hd,l,hl,ne,fun h => h _ iy _ iz close⟩
  obtain ⟨K,t⟩ := pg.remaining bad
  obtain ⟨h,patch⟩ := all K (distant K) _ (pg.common K)
  obtain ⟨ph,smaller⟩ := pg.repair patch bad t
  apply Nat.not_le_of_lt smaller
  apply best ⟨h,ph,?_⟩
  intro u hu z j
  by_cases r : G.Interior K.area u
  · exact distant K _ (r _ j)
  rw [patch.agree r] at hu
  exact ag hu _ j

#print axioms finish_root
end Family.Long
end Network.Net
end

/- 90. Network/RootShort.lean -/
section
/-! A triangle carrying the distinguished mark need not interact with any
other defect. Three turns restore the prescribed color and permit a
contraction keeping every pin. -/
namespace Network.Net.Family
open Hue
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S}
  {x y z : V} {e : E} {b : Hue} {k : C}

private theorem temporary (arm : (A.ring k).Arm x z) (j : G.Join x e z) (leaf : G.Leaf z)
    (side : (A.ring k).Side x y) (ne : A.hue k ≠ b) :
    ∃ (U : G.State C) (B : Family U), A.Turn B k x y b ∧ G.Join x (U.hole k) y ∧
      (∀ p d, G.I p d → G.Leaf p → d ≠ e → U.f d = S.f d) ∧
      ∀ p q d, p ≠ x → (A.ring k).Arm p q → G.Join p d q → U.f d = some (A.hue k) := by
  obtain ⟨T,pt,gap,mx,my,_⟩ := A.initial.at_edge k side (complete ne)
  have old := arm.hue (pt.runs k) j
  have cl := Closed.edge T.proper j old mx (leaf.miss j.right old ne)
  obtain ⟨B,_⟩ := pt.changed cl
  have yz : y ≠ z := fun h => side.onR.elim (fun i hi =>
    (A.ring k).on_not_leaf ⟨i,hi.trans h⟩ leaf)
  have turn := pt.turn k (complete ne) gap mx my cl (.inl rfl)
    (fun h => h.elim side.ne.symm yz) B
  refine ⟨_,B,turn,gap,?_,?_⟩
  · intro p d i l nd
    have off : ¬ (p = x ∨ p = z) := by
      rintro (rfl|rfl)
      · exact arm.not_leaf l
      exact nd (l _ _ i j.right)
    exact (State.change_off cl i off).trans (pt.pinned i l)
  · intro p q d nx h j'
    have nz : p ≠ z := fun he => h.not_leaf (he.symm ▸ leaf)
    rw [State.change_off cl j'.left (fun h => h.elim nx nz)]
    exact h.hue (pt.runs k) j'

theorem marked_triangle (A : Family S) (M : Catalog E)
    (cost : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f)
    (k : C) (small : ¬ 5 ≤ (A.ring k).n) (m : A.Mark k x) :
    ∃ T : G.Triangle, ∃ g, T.reduced.Proper g ∧ M.cost g ≤ M.cost S.f ∧ G.Pinned S.f g := by
  let R := A.ring k
  obtain ⟨z,arm,leaf⟩ := m
  obtain ⟨i,rfl⟩ := arm.1
  let j := R.next i
  let l := R.prev i
  let T := A.trinode k small i
  have mark : A.Mark k (R.v i) := ⟨z,arm,leaf⟩
  have full : ¬ G.Leaf T.w := by
    intro bad
    have side : R.Side (R.v l) (R.v i) := by simpa [l] using R.side l
    exact mark.no_mark side.rev ⟨_,R.arm l,bad⟩
  have lx : G.Leaf (R.out i) := (arm.unique (R.arm i)) ▸ leaf
  obtain ⟨b,ab⟩ := another (A.hue k)
  let c := third (A.hue k) b
  have tri : Tri (A.hue k) b c := complete ab
  obtain ⟨U,B,t,_,p,_⟩ := temporary (A := A) (R.arm i) (R.outer i) lx (R.side i) ab
  have bc : B.hue k ≠ c := t.hue.symm ▸ tri.2.2
  obtain ⟨W,D,u,_,q,_⟩ := temporary (A := B) (t.arm _ (R.arm i)) (R.outer i) lx t.side bc
  have ca : D.hue k ≠ A.hue k := u.hue.symm ▸ tri.2.1.symm
  have h := t.across _ (R.arm j)
  have off : R.v i ≠ R.out j := by
    intro eq
    exact (R.arm j).not_side (eq ▸ (R.side i).rev)
  have ret := u.bend _ off h
  obtain ⟨V',F,v,gap,r,rest⟩ := temporary (A := D) (u.arm _ (t.arm _ (R.arm i)))
    (R.outer i) lx u.side ca
  have same : V'.f T.p = some (A.hue k) :=
    ((v.arm _ (u.arm _ (t.arm _ (R.arm i)))).hue (F.runs k) T.xu).trans (congrArg some v.hue)
  have other : V'.f T.q = some (D.hue k) := rest _ _ _ T.xy.ne.symm ret (R.outer j)
  have hole : V'.f T.c = none := (congrArg V'.f ((R.join i).same gap)).trans (V'.uncolored k)
  have keep : G.Pinned S.f V'.f := by
    intro y d a l
    by_cases dh : d = T.p
    · subst d
      exact same.trans ((R.arm i).hue (A.runs k) T.xu).symm
    exact (r _ _ a l dh).trans ((q _ _ a l dh).trans (p _ _ a l dh))
  obtain ⟨g,pg,le,pin⟩ := T.project_pinned M V'.proper hole same other ca.symm full
  exact ⟨T,g,pg,Nat.le_trans le (cost V'),keep.trans pin⟩

#print axioms marked_triangle
end Network.Net.Family
end

/- 91. Network/RootCritical.lean -/
section
/-! A minimal failure with a specified pendant edge, compared at the
same vertex and edge types throughout the induction. -/
namespace Network.Net
variable {V E C : Type} {G : Net V E} {S : G.State C}
  {R : V → Prop} {M : Catalog E} {N : Catalog V} {x y : V} {e : E} {f g : Paint E}

namespace Fan
variable (F : G.Fan R)

theorem proj_root (pe : G.Pendant x e) : F.graph.Pendant (F.proj x) e := by
  obtain ⟨z,j,l⟩ := pe.tip
  have oz : ¬R z := fun rz => F.full z rz l
  refine ⟨z,?_,F.leaf oz l⟩
  by_cases r : R x
  · rw [F.pin r]
    exact F.cross r oz j.left j.right
  rw [F.same r]
  exact ⟨(F.outside r).mpr j.left,(F.outside oz).mpr j.right,j.ne⟩

theorem proj_away (a : F.graph.Away (F.proj x) (F.proj y)) : G.Away x y :=
  ⟨fun eq => a.1 (congrArg F.proj eq),fun adj => (F.proj_adj adj).elim a.1 a.2⟩

theorem lift_avoid (avoid : F.graph.Avoid (F.proj x) f)
    (keep : ∀ d, g d = none → G.Interior R d → ∀ y, G.I y d → G.Away x y)
    (agree : ∀ d, g d = none → ¬G.Interior R d → f d = none) :
    G.Avoid x g := by
  intro d hd y i
  by_cases r : G.Interior R d
  · exact keep _ hd r _ i
  exact F.proj_away (avoid (agree _ hd r) _ (F.edge r i))

end Fan


theorem RootReserved.use (R : G.RootReserved M x) (pf : G.Proper f) :
    ∃ h, G.Packing h ∧ M.cost h ≤ M.cost f ∧ G.Avoid x h ∧
      (M.cost f ≤ M.cost h → G.Pinned f h) := by
  by_cases mf : G.Minimum M f
  · obtain ⟨h,p,b,keep,a⟩ := R _ mf
    exact ⟨h,p,b.2 _ pf,a,fun _ => keep⟩
  obtain ⟨u,mu⟩ := G.minimum M
  obtain ⟨h,p,b,_,a⟩ := R _ mu
  refine ⟨h,p,b.2 _ pf,a,?_⟩
  exact fun low => False.elim (mf ⟨pf,fun v pv => Nat.le_trans low (b.2 _ pv)⟩)

structure RootCritical (G : Net V E) (N : Catalog V) (M : Catalog E)
    (x : V) (e : E) (f : Paint E) : Prop where
  conn : G.Connected
  root : G.Pendant x e
  input : G.Minimum M f
  fail : ¬G.RootSolution M x f
  small : ∀ K : Net V E, ∀ y, K.Connected → K.Pendant y e →
    K.order N < G.order N → K.RootReserved M y

namespace RootCritical

theorem smaller (B : G.RootCritical N M x e f) (F : G.Fan R)
    (sm : F.graph.order N < G.order N) :
    F.graph.RootReserved M (F.proj x) :=
  B.small _ _ (F.connected B.conn) (F.proj_root B.root) sm

theorem good (B : G.RootCritical N M x e f) : ¬G.Exceptional := by
  obtain ⟨z,j,l⟩ := B.root.tip
  exact fun h => h.no_leaf B.conn ⟨_,j.right⟩ l

theorem transfer (B : G.RootCritical N M x e f) (mg : G.Minimum M g) (keep : G.Pinned f g) :
    G.RootCritical N M x e g := by
  refine ⟨B.conn,B.root,mg,?_,B.small⟩
  rintro ⟨u,pu,mu,z,a⟩
  exact B.fail ⟨u,pu,mu,keep.trans z,a⟩

theorem no_triangle (B : G.RootCritical N M x e f) (T : G.Triangle)
    (pf : T.reduced.Proper g) (le : M.cost g ≤ M.cost f) (keep : G.Pinned f g) : False := by
  obtain ⟨u,pu,cu,au,pin⟩ := (B.smaller T.fan (T.smaller N)).use pf
  obtain ⟨v,pv,cv,eq,same⟩ := T.lift_details M pu
  have lower := B.input.2 _ pv.1
  have k := pin (by omega)
  refine B.fail ⟨v,pv,B.input.same_cost pv.1 (by omega),keep.trans (Pinned.trans ?_ eq),?_⟩
  · intro y d i l
    have out := T.leaf_out l
    exact k ((T.fan.outside out).mpr i) (T.fan.leaf out l)
  apply T.fan.lift_avoid au
  · exact fun d hd r => False.elim ((same d hd).1 r)
  exact fun d hd _ => (same d hd).2

theorem long (B : G.RootCritical N M x e S.f) (A : Family S)
    (bound : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f) : A.Long := by
  refine (A.long_or_triangle M bound).resolve_right ?_
  rintro ⟨D,u,pu,le,keep⟩
  exact B.no_triangle D pu le keep

theorem big (B : G.RootCritical N M x e S.f) (A : Family S)
    (bound : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f)
    (k : C) (onx : (A.ring k).On x) : 5 ≤ (A.ring k).n := by
  apply Classical.byContradiction
  intro short
  obtain ⟨z,_,arm,l⟩ := B.root.arm onx
  obtain ⟨T,w,pw,le,keep⟩ := A.marked_triangle M bound k short
    (show A.Mark k x from ⟨z,arm,l⟩)
  exact B.no_triangle T pw le keep

/-- Put the distinguished pendant color last by one global permutation.
The same transposition on the result restores all pinned colors. -/
theorem normalize (B : G.RootCritical N M x e f) :
    ∃ g, G.RootCritical N M x e g ∧ g e = some Hue.Z := by
  obtain ⟨a,he⟩ := B.root.ordinary B.input.state
  change f e = some a at he
  let rename := fun (u : Paint E) (d : E) => (u d).map (Hue.swap a Hue.Z)
  have legal {u : Paint E} (p : G.Proper u) : G.Proper (rename u) := by
    intro y d t c i j h k
    obtain ⟨b,hb,q⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨z,hz,s⟩ := Option.map_eq_some_iff.mp k
    exact p i j hb (hz.trans (congrArg some (Hue.swap_inj _ _ (s.trans q.symm))))
  have cost (u : Paint E) : M.cost (rename u) = M.cost u := by
    simp [Catalog.cost,Catalog.blanks,rename]
  refine ⟨rename f,⟨B.conn,B.root,
    B.input.same_cost (legal B.input.1) (Nat.le_of_eq (cost _)),?_,B.small⟩,by simp [rename,he]⟩
  rintro ⟨g,pg,mg,pin,ag⟩
  refine B.fail ⟨rename g,⟨legal pg.1,?_⟩,mg.same_cost (legal pg.1) (Nat.le_of_eq (cost _)),?_,?_⟩
  · intro d hd y i
    obtain ⟨s,t,h⟩ := pg.2 _ (Option.map_eq_none_iff.mp hd) _ i
    exact ⟨s,t,fun k hk => h k (Option.map_eq_none_iff.mp hk)⟩
  · intro y d i l
    have h := pin i l
    unfold rename at *
    rw [h]
    simp [Option.map_map,Function.comp_def]
  · exact fun _ h => ag (Option.map_eq_none_iff.mp h)

#print axioms normalize
end RootCritical
end Network.Net
end

/- 92. Network/Effective.lean -/
section
/-! Interpretation of the computed alternatives inside the host. -/
namespace Network.Net
open Packing.Local
open Packing.Dense

def CheckedTable := (sizes.all fun p => validated p.1 p.2) = true

variable {V E : Type} {G : Net V E} {R : V → Prop}
  {n : Nat} {g : Graph} {N : Catalog V} {M : Catalog E}
  {c : List Nat} {ports : List Nat} {a : Action} {D : G.Chart R n g}

namespace Chart
theorem direct (ex : D.ExactEdges) (cov : coversPorts n g ports = true) (ok : packing g c = true)
    (bd : boundary g c ports false = true) : G.Patchable R := by
  intro f same
  obtain ⟨h,ph⟩ := D.paint f Palette.basic ok
  exact ⟨h,(ph.patch ok ((D.lists ex cov).fits same) bd).mono (packing_data ok).2.1⟩

theorem two_special_ports (h : pairPorts n g ports = true) :
    ∃ i j, ports = [i,j] ∧ 3 ≤ n ∧ i < n ∧ j < n ∧ i ≠ j ∧
      (nbrs n g i).length = 2 ∧ (nbrs n g j).length = 2 := by
  match ports with
  | [i,j] =>
    exact ⟨i,j,rfl,by simpa [pairPorts,and_assoc] using h⟩
  | [] | [_] | _::_::_::_ => simp [pairPorts] at h

def Irreducible (D : G.Chart R n g) : Prop :=
  ∀ {i j : Nat} {e d : E} {c : List Nat}, D.Gates i j e d → 3 ≤ n → packing g c = true →
    c.count 3 = 1 → boundary g c [i,j] true = true → buffer g c [i,j] = true → False

theorem effective (good : ¬G.Exceptional) (no : D.Irreducible) (ex : D.ExactEdges)
    (valid : cert n g a c = true) : G.Patchable R := by
  cases a with
  | P =>
    obtain ⟨len,ok⟩ := andTrue valid
    have sz : n = 10 := beq_iff_eq.mp len
    subst n
    exact False.elim (good (.inl ⟨(D.model ex).rename _ ok⟩))
  | T =>
    obtain ⟨len,ok⟩ := andTrue valid
    have sz : n = 12 := beq_iff_eq.mp len
    subst n
    exact False.elim (good (.inr ⟨(D.model ex).rename _ ok⟩))
  | reduce =>
    simp only [cert,Bool.and_eq_true,beq_iff_eq,and_assoc] at valid
    obtain ⟨two,pnt,one,bd,buf⟩ := valid
    have cov := covers n g
    have ok := verifies pnt
    obtain ⟨i,j,eq,sz,hi,hj,ne,li,lj⟩ := two_special_ports two
    rw [eq] at cov bd buf
    obtain ⟨e,ie,oe⟩ := D.gate hi li
    obtain ⟨d,id,od⟩ := D.gate hj lj
    have gates : D.Gates i j e d := ⟨hi,hj,ne,ie,id,oe,od,D.lists ex cov⟩
    exact False.elim (no gates sz ok one bd buf)
  | ordinary | pack =>
    obtain ⟨ok,bd⟩ := andTrue valid
    exact direct ex (covers n g) (verifies ok) bd

theorem read_word (tested : CheckedTable) {m : Nat} {w : Word} {ch : Graph}
    {D : G.Chart R (w.length+m) (base m w ++ ch)}
    (good : ¬G.Exceptional) (no : D.Irreducible) (ex : D.ExactEdges)
    (size : (w.length,m) ∈ sizes) (stuck : Extends m (w.length-1) [1] w.reverse)
    (matching : ch ∈ matchings (allowedChords m w)) : G.Patchable R := by
  have orbit := classification size stuck
  rw [List.reverse_reverse] at orbit
  obtain ⟨a,c,valid⟩ := action tested size orbit matching
  exact effective good no ex valid

theorem effective_word (tested : CheckedTable) {m : Nat} {w : Word} {ch : Graph}
    {D : G.Chart R (w.length+m) (base m w ++ ch)}
    {baseColor : Paint E} (B : G.Critical N M baseColor) (paid : G.Paid M R baseColor) (ex : D.ExactEdges)
    (size : (w.length,m) ∈ sizes) (stuck : Extends m (w.length-1) [1] w.reverse)
    (matching : ch ∈ matchings (allowedChords m w)) : G.Patchable R := by
  refine read_word tested B.good ?_ ex size stuck matching
  intro i j e d s gates sz ok one bd buf
  exact gates.impossible B paid sz ok one bd buf

#print axioms effective_word
end Chart
end Network.Net
end

/- 93. Network/Induction.lean -/
section
/-!
The general proof from the finite table. The closed kernel check of
the table is kept separate in Network.Tests.
-/
namespace Network.Net
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {M : Catalog E} {N : Catalog V}

namespace Family.Duo
variable (K : Duo L)

theorem ordered_patch (book : CheckedTable) (B : G.Critical N M S.f) (mf : G.Minimum M S.f)
    (order : K.n ≤ K.m) : G.Patchable K.area := by
  by_cases op : K.Free
  · exact K.patchable op
  obtain ⟨F,anchor⟩ := K.numbered
  obtain ⟨ch,matching,D,ex⟩ := F.chart
  have size : (F.word.length,K.m) ∈ Packing.Dense.sizes := by
    rw [F.length]
    exact K.size op order
  exact Chart.effective_word book B (K.paid M mf) ex size (F.accepted anchor op) matching

theorem repair (book : CheckedTable) (B : G.Critical N M S.f) (mf : G.Minimum M S.f) :
    G.Patchable K.area := by
  rcases Nat.le_total K.n K.m with h|h
  · exact K.ordered_patch book B mf h
  · rw [←K.swap_area]
    exact K.swap.ordered_patch book B mf h

end Family.Duo

theorem Critical.impossible (book : CheckedTable) {f : Paint E} (B : G.Critical N M f) :
    False := by
  obtain ⟨S,A,high,keep⟩ := B.input.best
  have opt := B.input.same_cost S.proper (S.cost_le M)
  have active := B.transfer opt keep
  have long := active.long A (fun U => Nat.le_trans (U.cost_le M) (B.input.2 _ S.proper))
  exact active.fail (long.finish high opt (Catalog.fin _) (fun K => K.repair book active opt))

theorem prescribed_by_table (book : CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional) : G.Reserved M := by
  apply Classical.byContradiction
  intro h
  obtain ⟨H,f,bad⟩ := critical_of_failure N conn ok h
  exact bad.impossible book

theorem by_table (book : CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional) : G.Solved M :=
  (prescribed_by_table book N M conn ok).solved

#print axioms prescribed_by_table
#print axioms by_table
end Network.Net
end

/- 94. Network/RootInduction.lean -/
section
/-! The second induction. Neither kind of contraction can remove the
pendant edge. A two-port contraction is only used away from its root. -/
namespace Network.Net
open Packing.Local
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {R : V → Prop} {M : Catalog E} {N : Catalog V} {x : V} {e : E}
  {f : Paint E} {n : Nat} {g : Graph}

namespace RootCritical

theorem no_cut (B : G.RootCritical N M x e f) (D : G.Chart R n g) (paid : G.Paid M R f)
    (away : ∀ y, R y → G.Away x y) : D.Irreducible := by
  intro i j a d c gates size ok one bd buf
  obtain ⟨mf,same,l,m,ne,il,im,hl,hm,has⟩ := paid.funds
  obtain ⟨u,v,ou,ov,F⟩ := gates.tripod il has
  obtain ⟨k,hk,ki,kj⟩ : ∃ k, k < n ∧ k ≠ i ∧ k ≠ j := by
    by_cases h : 0 = i ∨ 0 = j
    · by_cases w : 1 = i ∨ 1 = j
      · exact ⟨2,by omega,by omega,by omega⟩
      · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨0,by omega,by omega,by omega⟩
  have small := F.smaller N (D.inside hk) (fun h => ki (D.inj hk gates.left h))
    (fun h => ou (h ▸ D.inside hk)) (fun h => ov (h ▸ D.inside hk))
    (fun h => kj (D.inj hk gates.right h))
  obtain ⟨w,pw,cw,keep⟩ := gates.push F M mf.1 same ne il im hl hm
  obtain ⟨z,pz,cz,az,pin⟩ := (B.smaller F.fan small).use pw
  obtain ⟨t,pt,ct,eq,patch⟩ := gates.pull_details F M pz ok one bd buf
  have lower := mf.2 t pt.1
  have k := pin (by omega)
  refine B.fail ⟨t,pt,mf.same_cost pt.1 (by omega),keep.trans (Pinned.trans ?_ eq),?_⟩
  · intro y a ia leaf
    have out : ¬R y := fun r => (D.site.good r).1 leaf
    exact k ((F.fan.outside out).mpr ia) (F.fan.leaf out leaf)
  apply F.fan.lift_avoid az
  · exact fun _ _ r _ ix => away _ (r _ ix)
  exact fun _ h off => (patch.agree off).symm.trans h

theorem ordered (B : G.RootCritical N M x e S.f) (book : CheckedTable) (K : Family.Duo L) (mf : G.Minimum M S.f)
    (away : ∀ y, K.area y → G.Away x y) (order : K.n ≤ K.m) : G.Patchable K.area := by
  by_cases op : K.Free
  · exact K.patchable op
  obtain ⟨F,anchor⟩ := K.numbered
  obtain ⟨ch,matching,D,ex⟩ := F.chart
  have size : (F.word.length,K.m) ∈ Packing.Dense.sizes := by
    rw [F.length]
    exact K.size op order
  exact Chart.read_word book B.good (B.no_cut D (K.paid M mf) away) ex size
    (F.accepted anchor op) matching

theorem repair (B : G.RootCritical N M x e S.f) (book : CheckedTable) (mf : G.Minimum M S.f)
    (K : Family.Duo L) (away : ∀ y, K.area y → G.Away x y) : G.Patchable K.area := by
  rcases Nat.le_total K.n K.m with h|h
  · exact B.ordered book K mf away h
  rw [←K.swap_area] at away ⊢
  exact B.ordered book K.swap mf away h

theorem impossible (B : G.RootCritical N M x e f) (book : CheckedTable) : False := by
  obtain ⟨u,D,col⟩ := B.normalize
  have mf := D.input
  let Index := Fin (M.cost u)
  let H := Catalog.fin (M.cost u)
  have opt : ∀ T : G.State Index, G.Minimum M T.f :=
    fun T => mf.same_cost T.proper (T.cost_le M)
  obtain ⟨T,A,hi,pin,settled⟩ := Family.settle H D.root mf.state col
  have crit := D.transfer (opt T) pin
  have bound : ∀ U : G.State Index, M.cost U.f ≤ M.cost T.f := fun U => (opt U).2 _ T.proper
  apply crit.fail
  exact (crit.long A bound).finish_root H hi (opt T) crit.root
    (crit.big A bound) settled (crit.repair book (opt T))

end RootCritical

theorem root_prescribed (book : CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (root : G.Pendant x e) : G.RootReserved M x := by
  intro f mf
  apply Classical.byContradiction
  intro bad
  let Bad := fun K : Net V E => ∃ y u, K.Connected ∧ K.Pendant y e ∧
    K.Minimum M u ∧ ¬K.RootSolution M y u
  obtain ⟨⟨H,y,u,con,pe,mu,fail⟩,best⟩ := minimize (fun K : {J // Bad J} => K.val.order N)
    ⟨G,x,f,conn,root,mf,bad⟩
  have crit : H.RootCritical N M y e u := by
    refine ⟨con,pe,mu,fail,?_⟩
    intro K z q p lt g mg
    exact Classical.byContradiction (fun no =>
      Nat.not_le_of_lt lt (best ⟨K,z,g,q,p,mg,no⟩))
  exact crit.impossible book

theorem root_by_table (book : CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (root : G.Pendant x e) :
    ∃ g, G.Packing g ∧ G.Minimum M g ∧ G.Avoid x g := by
  obtain ⟨f,mf⟩ := G.minimum M
  obtain ⟨g,p,m,_,a⟩ := root_prescribed book N M conn root f mf
  exact ⟨g,p,m,a⟩

#print axioms root_prescribed
#print axioms root_by_table
end Network.Net
end

/- 95. Network/Catalogs.lean -/
section
/-! Finite catalogs for the padding construction. -/
namespace Network

theorem Lists.map_inj {α β : Type} {f : α → β} {l : List α}
    (h : Function.Injective f) (nd : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ ne eq => ne (h eq)) nd

namespace Catalog
variable {α β : Type} (A : Catalog α) (B : Catalog β)

def sum : Catalog (α ⊕ β) where
  all := A.all.map Sum.inl ++ B.all.map Sum.inr
  nodup := by
    refine List.nodup_append.mpr ⟨Lists.map_inj (fun _ _ => Sum.inl.inj) A.nodup,
      Lists.map_inj (fun _ _ => Sum.inr.inj) B.nodup,?_⟩
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    intro eq
    contradiction
  mem := by
    intro u
    cases u <;> simp [A.mem,B.mem]

def product : Catalog (α × β) where
  all := A.all.flatMap fun a => B.all.map (Prod.mk a)
  nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun a _ =>
      Lists.map_inj (fun _ _ h => (Prod.mk.inj h).2) B.nodup, ?_⟩
    apply List.Pairwise.imp _ A.nodup
    intro a b ne u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact fun eq => ne (Prod.mk.inj eq).1
  mem := by
    rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a,A.mem _,List.mem_map.mpr ⟨b,B.mem _,rfl⟩⟩

theorem cost_sum (f : Paint (α ⊕ β)) :
    (A.sum B).cost f = A.cost (fun e => f (.inl e)) + B.cost (fun t => f (.inr t)) := by
  simp [cost,blanks,sum,List.filter_map,Function.comp_def]

theorem no_blanks (f : Paint α) (p : ∀ e, f e ≠ none) : A.cost f = 0 := by
  have emp : A.blanks f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun e m => p _ (A.blank.mp m)
  simp [cost,emp]

end Catalog
end Network
end

/- 96. Network/Components.lean -/
section
/-!
Disconnected auxiliary graphs. If every nonempty union of components
has a leaf, the prescribed-color theorem applies separately on each
component. All edge and vertex labels are retained, even unused ones.
-/
namespace Network.Net

variable {V E : Type} (G : Net V E)

/-- A union of components. -/
def Part (P : V → Prop) := ∀ ⦃x y⦄, G.Adj x y → P x → P y

def Rooted := ∀ P : V → Prop, G.Part P → (∃ v, G.Live v ∧ P v) →
    ∃ v, G.Live v ∧ P v ∧ G.Leaf v

namespace Part
variable {G} {P : V → Prop} {x y z : V} {e d : E} {f g : Paint E}
  (h : G.Part P)

include h in
theorem compl : G.Part (fun x => ¬ P x) := by
  rintro p q ⟨a,j⟩ np pq
  exact np (h ⟨a,j.rev⟩ pq)

include h in
theorem fill (ix : G.I x e) (px : P x) : G.Interior P e := by
  intro y iy
  by_cases he : x = y
  · exact he ▸ px
  exact h ⟨e,ix,iy,he⟩ px

def net : Net V E where
  I x e := G.I x e ∧ P x
  ends := by
    rintro x e ⟨i,p⟩
    obtain ⟨y,ne,iy,both⟩ := G.ends i
    exact ⟨y,ne,⟨iy,h ⟨_,i,iy,ne⟩ p⟩,fun z iz => both _ iz.1⟩
  simple := fun ne i j k l => G.simple ne i.1 j.1 k.1 l.1
  cubic := by
    rintro x e d ⟨ie,p⟩ ⟨id,_⟩ ne
    obtain ⟨t,it,et,dt,all⟩ := G.cubic ie id ne
    exact ⟨t,⟨it,p⟩,et,dt,fun a ia => all _ ia.1⟩

theorem live : h.net.Live x ↔ G.Live x ∧ P x :=
  ⟨fun ⟨a,i,p⟩ => ⟨⟨a,i⟩,p⟩,fun ⟨⟨a,i⟩,p⟩ => ⟨a,i,p⟩⟩

theorem leaf (i : G.Leaf x) : h.net.Leaf x :=
  fun _ _ ia ib => i _ _ ia.1 ib.1

theorem adj (p : P x) (a : G.Adj x y) : h.net.Adj x y := by
  have q := h a p
  obtain ⟨e,j⟩ := a
  exact ⟨e,⟨j.left,p⟩,⟨j.right,q⟩,j.ne⟩

theorem close (p : P x) (c : G.Close x y) : P y ∧ h.net.Close x y := by
  rcases c with rfl|j|⟨z,a,b⟩
  · exact ⟨p,.inl rfl⟩
  · exact ⟨h j p,.inr (.inl (h.adj p j))⟩
  · exact ⟨h b (h a p),.inr (.inr ⟨z,h.adj p a,h.adj (h a p) b⟩)⟩

theorem smaller (N : Catalog V) (outside : ∃ x, G.Live x ∧ ¬P x) :
    h.net.order N < G.order N := by
  obtain ⟨z,l,out⟩ := outside
  have nd : (h.net.vertices N).Nodup := N.nodup.sublist List.filter_sublist
  exact Lists.strict nd
    (fun _ m => G.vertices_mem.mpr (h.live.mp (h.net.vertices_mem.mp m)).1)
    (G.vertices_mem.mpr l) (fun m => out (h.live.mp (h.net.vertices_mem.mp m)).2)

theorem rooted (all : G.Rooted) : h.net.Rooted := by
  rintro Q q ⟨x,l,m⟩
  obtain ⟨lx,px⟩ := h.live.mp l
  have part : G.Part (fun y => P y ∧ Q y) :=
    fun _ _ a r => ⟨h a r.1,q (h.adj r.1 a) r.2⟩
  obtain ⟨v,lv,⟨pv,qv⟩,f⟩ := all _ part ⟨x,lx,px,m⟩
  exact ⟨v,h.live.mpr ⟨lv,pv⟩,qv,h.leaf f⟩

/-- Transfer one side's packing guarantees to a joint coloring. -/
theorem safe (p : h.net.Packing f) (agree : ∀ ⦃v a⦄, P v → G.I v a → g a = f a)
    (px : P x) (ix : G.I x e) (b : g e = none) :
    ¬G.Leaf x ∧ ¬G.Marked x ∧
    ∀ d, g d = none → e ≠ d → ∀ y, G.I y d → ¬G.Close x y := by
  have z := p.2 e ((agree px ix).symm.trans b) x ⟨ix,px⟩
  refine ⟨fun l => z.1 (h.leaf l),?_,?_⟩
  · rintro ⟨y,a,l⟩
    exact z.2.1 ⟨y,h.adj px a,h.leaf l⟩
  · intro d m ne y iy c
    obtain ⟨py,cy⟩ := h.close px c
    exact z.2.2 d ((agree py iy).symm.trans m) ne y ⟨iy,py⟩ cy

end Part

open Classical in
noncomputable def mix (A : E → Prop) (f g : Paint E) : Paint E :=
  fun e => if A e then f e else g e

variable {G} {N : Catalog V} {M : Catalog E} {f g : Paint E} {P : V → Prop}

theorem mix_cost (M : Catalog E) (A : E → Prop) (f g : Paint E) :
    M.cost (mix A f g) + M.cost (mix A g f) = M.cost f + M.cost g := by
  classical
  unfold Catalog.cost Catalog.blanks
  induction M.all with
  | nil => simp
  | cons e es ih =>
    by_cases i : A e <;> by_cases a : f e = none <;> by_cases b : g e = none <;>
      simp only [List.filter_cons,mix,i,a,b,decide_true,decide_false,
        if_true,if_false,Bool.false_eq_true,List.length_cons] at * <;> omega

theorem Part.combine (h : G.Part P) (M : Catalog E)
    (yes : h.net.Reserved M) (no : h.compl.net.Reserved M) : G.Reserved M := by
  classical
  intro f mf
  let A := G.Interior P
  let full : Paint E := fun _ => some Hue.X
  let u := mix A f full
  let v := mix A full f
  have pos : ∀ ⦃x e⦄, P x → G.I x e → A e := fun _ _ p i => h.fill i p
  have neg : ∀ ⦃x e⦄, ¬P x → G.I x e → ¬A e := fun _ _ q i => outer i q
  have pu : h.net.Proper u := by
    rintro x e d t ⟨i,p⟩ ⟨j,_⟩ a b
    exact @mf.1 x e d t i j (by simpa [u,mix,pos p i] using a) (by simpa [u,mix,pos p j] using b)
  have pv : h.compl.net.Proper v := by
    rintro x e d t ⟨i,p⟩ ⟨j,_⟩ a b
    exact @mf.1 x e d t i j (by simpa [v,mix,neg p i] using a) (by simpa [v,mix,neg p j] using b)
  obtain ⟨s,ps,cs,hs⟩ := yes.use pu
  obtain ⟨t,pt,ct,ht⟩ := no.use pv
  let g := mix A s t
  have left : ∀ ⦃x e⦄, P x → G.I x e → g e = s e := fun _ _ p i => if_pos (pos p i)
  have right : ∀ ⦃x e⦄, ¬P x → G.I x e → g e = t e := fun _ _ p i => if_neg (neg p i)
  have pg : G.Packing g := by
    constructor
    · intro x e d a i j ca cb
      by_cases p : P x
      · exact @ps.1 x e d a ⟨i,p⟩ ⟨j,p⟩ ((left p i).symm.trans ca) ((left p j).symm.trans cb)
      · exact @pt.1 x e d a ⟨i,p⟩ ⟨j,p⟩ ((right p i).symm.trans ca) ((right p j).symm.trans cb)
    · intro e b x i
      by_cases p : P x
      · exact h.safe ps left p i b
      · exact h.compl.safe pt right p i b
  have c : M.cost u + M.cost v = M.cost f + 0 :=
    (mix_cost M A f full).trans (by rw [Catalog.no_blanks M full (fun _ => Option.some_ne_none _)])
  have d : M.cost g + M.cost (mix A t s) = M.cost s + M.cost t := mix_cost M A s t
  have small := mf.2 _ pg.1
  refine ⟨g,pg,by omega,?_⟩
  intro x e i leaf
  by_cases p : P x
  · exact (left p i).trans ((hs (by omega) ⟨i,p⟩ (h.leaf leaf)).trans (if_pos (pos p i)))
  · exact (right p i).trans ((ht (by omega) ⟨i,p⟩ (h.compl.leaf leaf)).trans (if_neg (neg p i)))

theorem Rooted.solve (test : CheckedTable) (N : Catalog V) (M : Catalog E)
    (h : G.Rooted) : G.Reserved M := by
  apply Classical.byContradiction
  intro bad
  let Bad := fun H : Net V E => H.Rooted ∧ ¬H.Reserved M
  obtain ⟨⟨H,all,fail⟩,best⟩ := minimize (fun H : {K // Bad K} => H.val.order N) ⟨G,h,bad⟩
  have ok : ∀ K : Net V E, K.Rooted → K.order N < H.order N → K.Reserved M := by
    intro K k lt
    exact Classical.byContradiction (fun no => Nat.not_le_of_lt lt (best ⟨K,k,no⟩))
  by_cases any : ∃ x, H.Live x
  · by_cases c : H.Connected
    · obtain ⟨x,l,_,leaf⟩ := all (fun _ => True) (fun _ _ _ _ => trivial)
        ⟨_,any.choose_spec,trivial⟩
      exact fail (prescribed_by_table test N M c (fun ex => ex.no_leaf c l leaf))
    apply c
    intro Q yes part x lx
    apply Classical.byContradiction
    intro nx
    have a : H.Part Q := part
    have lt := a.smaller N ⟨_,lx,nx⟩
    have lt' := a.compl.smaller N ⟨_,yes.choose_spec.1,fun h => h yes.choose_spec.2⟩
    exact fail (a.combine M (ok _ (a.rooted all) lt) (ok _ (a.compl.rooted all) lt'))
  · exact fail (fun f m => ⟨f,⟨m.1,fun e _ x ix => False.elim (any ⟨x,e,ix⟩)⟩,
      Nat.le_refl _,Pinned.refl _ _⟩)

#print axioms Rooted.solve
end Network.Net
end

/- 97. Network/Targeted.lean -/
section
/-! One specified marked vertex in each component. The avoidances
survive reassembly. At equal cost all pendant colors are preserved. -/
namespace Network.Net
variable {V E : Type} {G : Net V E} {P U : V → Prop} {M : Catalog E}

def Separated (G : Net V E) (U : V → Prop) :=
  ∀ x, G.Live x → U x → G.Marked x ∧ ∀ y, G.Live y → U y → x ≠ y →
    ∃ P : V → Prop, G.Part P ∧ P x ∧ ¬P y

def Targeted (G : Net V E) (M : Catalog E) (U : V → Prop) :=
  ∀ f, G.Proper f → ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f ∧
    (M.cost f ≤ M.cost g → G.Pinned f g) ∧ ∀ x, U x → G.Avoid x g

theorem Part.separated (h : G.Part P) (s : G.Separated U) : h.net.Separated U := by
  intro x lx ux
  obtain ⟨liv,px⟩ := h.live.mp lx
  obtain ⟨⟨z,a,t⟩,apart⟩ := s x liv ux
  refine ⟨⟨z,h.adj px a,h.leaf t⟩,?_⟩
  intro y ly uy ne
  obtain ⟨Q,q,qx,qy⟩ := apart y (h.live.mp ly).1 uy ne
  refine ⟨Q,?_,qx,qy⟩
  rintro u v ⟨e,uv⟩
  exact q ⟨e,uv.left.1,uv.right.1,uv.ne⟩

theorem Part.together (h : G.Part P) (yes : h.net.Targeted M U)
    (no : h.compl.net.Targeted M U) : G.Targeted M U := by
  classical
  intro f pf
  let A := G.Interior P
  let full : Paint E := fun _ => some Hue.X
  let u := mix A f full
  let v := mix A full f
  have pos : ∀ ⦃x e⦄, P x → G.I x e → A e := fun _ _ p i => h.fill i p
  have neg : ∀ ⦃x e⦄, ¬P x → G.I x e → ¬A e := fun _ _ q i => outer i q
  have pu : h.net.Proper u := by
    rintro x e d t ⟨i,p⟩ ⟨j,_⟩ a b
    exact @pf x e d t i j (by simpa [u,mix,pos p i] using a) (by simpa [u,mix,pos p j] using b)
  have pv : h.compl.net.Proper v := by
    rintro x e d t ⟨i,p⟩ ⟨j,_⟩ a b
    exact @pf x e d t i j (by simpa [v,mix,neg p i] using a) (by simpa [v,mix,neg p j] using b)
  obtain ⟨s,ps,cs,ks,hs⟩ := yes u pu
  obtain ⟨t,pt,ct,kt,ht⟩ := no v pv
  let g := mix A s t
  have left : ∀ ⦃x e⦄, P x → G.I x e → g e = s e := fun _ _ p i => if_pos (pos p i)
  have right : ∀ ⦃x e⦄, ¬P x → G.I x e → g e = t e := fun _ _ p i => if_neg (neg p i)
  have pg : G.Packing g := by
    constructor
    · intro x e d a i j ca cb
      by_cases p : P x
      · exact @ps.1 x e d a ⟨i,p⟩ ⟨j,p⟩ ((left p i).symm.trans ca) ((left p j).symm.trans cb)
      · exact @pt.1 x e d a ⟨i,p⟩ ⟨j,p⟩ ((right p i).symm.trans ca) ((right p j).symm.trans cb)
    · intro e b x i
      by_cases p : P x
      · exact h.safe ps left p i b
      · exact h.compl.safe pt right p i b
  have c : M.cost u + M.cost v = M.cost f + 0 :=
    (mix_cost M A f full).trans (by rw [Catalog.no_blanks M full (fun _ => Option.some_ne_none _)])
  have d : M.cost g + M.cost (mix A t s) = M.cost s + M.cost t := mix_cost M A s t
  refine ⟨g,pg,by omega,?_,?_⟩
  · intro small x d i leaf
    by_cases p : P x
    · exact (left p i).trans ((ks (by omega) ⟨i,p⟩ (h.leaf leaf)).trans (if_pos (pos p i)))
    · exact (right p i).trans ((kt (by omega) ⟨i,p⟩ (h.compl.leaf leaf)).trans (if_neg (neg p i)))
  intro x ux e he y iy
  by_cases p : P y
  · have r := hs x ux ((left p iy).symm.trans he) y ⟨iy,p⟩
    exact ⟨r.1,fun a => r.2 (h.adj p a)⟩
  have r := ht x ux ((right p iy).symm.trans he) y ⟨iy,p⟩
  exact ⟨r.1,fun a => r.2 (h.compl.adj p a)⟩

theorem not_live_avoid {x : V} (out : ¬G.Live x) (f : Paint E) : G.Avoid x f := by
  intro e _ y iy
  exact ⟨fun eq => out ⟨_,eq ▸ iy⟩,fun ⟨_,j⟩ => out ⟨_,j.right⟩⟩

theorem Rooted.targeted (test : CheckedTable) (N : Catalog V) (M : Catalog E)
    (h : G.Rooted) (s : G.Separated U) : G.Targeted M U := by
  apply Classical.byContradiction
  intro bad
  let Bad := fun H : Net V E => H.Rooted ∧ H.Separated U ∧ ¬H.Targeted M U
  obtain ⟨⟨H,roots,sep,fail⟩,best⟩ := minimize (fun H : {K // Bad K} => H.val.order N)
    ⟨G,h,s,bad⟩
  have ok : ∀ K : Net V E, K.Rooted → K.Separated U → K.order N < H.order N →
      K.Targeted M U := by
    intro K k q lt
    exact Classical.byContradiction (fun no => Nat.not_le_of_lt lt (best ⟨K,k,q,no⟩))
  by_cases c : H.Connected
  · apply fail
    intro f pf
    by_cases any : ∃ x, H.Live x ∧ U x
    · obtain ⟨x,lx,ux⟩ := any
      obtain ⟨⟨z,⟨e,j⟩,leaf⟩,apart⟩ := sep _ lx ux
      obtain ⟨g,pg,le,ag,pin⟩ := (root_prescribed test N M c
        (show H.Pendant x e from ⟨_,j,leaf⟩)).use pf
      refine ⟨g,pg,le,pin,?_⟩
      intro y uy
      by_cases ly : H.Live y
      · have same : x = y := by
          apply Classical.byContradiction
          intro ne
          obtain ⟨D,d,dx,dy⟩ := apart _ ly uy ne
          exact dy (c D ⟨_,lx,dx⟩ d y ly)
        exact same ▸ ag
      exact not_live_avoid ly _
    obtain ⟨g,pg,le,pin⟩ := (roots.solve test N M).use pf
    exact ⟨_,pg,le,pin,fun x ux => not_live_avoid (fun l => any ⟨_,l,ux⟩) g⟩
  apply c
  intro Q yes part x lx
  apply Classical.byContradiction
  intro nx
  have a : H.Part Q := part
  have lt := a.smaller N ⟨_,lx,nx⟩
  have lt' := a.compl.smaller N ⟨_,yes.choose_spec.1,fun h => h yes.choose_spec.2⟩
  exact fail (a.together (ok _ (a.rooted roots) (a.separated sep) lt)
    (ok _ (a.compl.rooted roots) (a.compl.separated sep) lt'))

#print axioms Rooted.targeted
end Network.Net
end

/- 98. Network/Split.lean -/
section
/-!
Split the edges in a specified set, giving each old incidence a fresh
pendant edge. Unsplit edges keep their two old incidences. If at least
one live edge is split, every remaining component contains a leaf.
-/
namespace Network.Net.Split

abbrev Tip (V E : Type) := V × E
abbrev Vertex (V E : Type) := V ⊕ Tip V E
abbrev Edge (V E : Type) := E ⊕ Tip V E

variable {V E : Type} (G : Net V E) (S : E → Prop)

open Classical in
noncomputable def label (x : V) (e : E) : Edge V E :=
  if S e then .inr (x,e) else .inl e

def under : Edge V E → E := Sum.elim id Prod.snd

def inc : Vertex V E → Edge V E → Prop
  | .inl x, .inl e => G.I x e ∧ ¬ S e
  | .inl x, .inr t => x = t.1 ∧ G.I x t.2 ∧ S t.2
  | .inr t, a => a = .inr t ∧ G.I t.1 t.2 ∧ S t.2

variable {G S} {x y z : V} {u v : Vertex V E} {t : Tip V E}
  {e d : E} {a b : Edge V E}

@[simp] theorem under_label (S : E → Prop) (x : V) (e : E) :
    under (label S x e) = e := by
  classical
  by_cases h : S e <;> simp [label,under,h]

theorem inj {S : E → Prop} (h : label S x e = label S x d) : e = d := by
  simpa only [under_label] using congrArg under h

theorem image (S : E → Prop) (i : G.I x e) : inc G S (.inl x) (label S x e) := by
  classical
  by_cases h : S e
  · rw [label,if_pos h]
    exact ⟨rfl,i,h⟩
  · rw [label,if_neg h]
    exact ⟨i,h⟩

theorem source (i : inc G S (.inl x) a) : ∃ e, G.I x e ∧ label S x e = a := by
  classical
  cases a with
  | inl e => exact ⟨e,i.1,if_neg i.2⟩
  | inr t =>
    obtain ⟨w,d⟩ := t
    obtain ⟨rfl,p,q⟩ : x = w ∧ G.I x d ∧ S d := i
    exact ⟨d,p,if_pos q⟩

theorem old (i : inc G S u (.inl e)) : ∃ x, u = .inl x ∧ G.I x e ∧ ¬S e := by
  cases u with
  | inl x => exact ⟨x,rfl,i⟩
  | inr t => exact False.elim (by have := i.1; contradiction)

theorem fresh (i : inc G S u (.inr t)) :
    G.I t.1 t.2 ∧ S t.2 ∧ (u = .inl t.1 ∨ u = .inr t) := by
  cases u with
  | inl x =>
    have eq : x = t.1 := i.1
    exact ⟨eq ▸ i.2.1,i.2.2,.inl (congrArg Sum.inl eq)⟩
  | inr s =>
    have eq : t = s := Sum.inr.inj i.1
    subst s
    exact ⟨i.2.1,i.2.2,.inr rfl⟩

theorem ends (i : inc G S u a) :
    ∃ v, u ≠ v ∧ inc G S v a ∧ ∀ w, inc G S w a → w = u ∨ w = v := by
  cases a with
  | inl e =>
    obtain ⟨x,rfl,ix,k⟩ := old i
    obtain ⟨y,n,j,both⟩ := G.ends ix
    refine ⟨.inl y,fun h => n (Sum.inl.inj h),⟨j,k⟩,?_⟩
    intro w l
    obtain ⟨z,rfl,iz,_⟩ := old l
    exact (both z iz).imp (congrArg Sum.inl) (congrArg Sum.inl)
  | inr t =>
    obtain ⟨ix,k,h|h⟩ := fresh i
    · subst u
      exact ⟨.inr t,by simp,⟨rfl,ix,k⟩,fun _ j => (fresh j).2.2⟩
    · subst u
      exact ⟨.inl t.1,by simp,⟨rfl,ix,k⟩,fun _ j => Or.symm (fresh j).2.2⟩

theorem simple (n : u ≠ v) (i : inc G S u a) (j : inc G S v a)
    (r : inc G S u b) (s : inc G S v b) : a = b := by
  cases u with
  | inr t => exact i.1.trans r.1.symm
  | inl x =>
    cases v with
    | inr t => exact j.1.trans s.1.symm
    | inl y =>
      have ne : x ≠ y := fun h => n (congrArg _ h)
      cases a with
      | inr t => exact False.elim (ne (i.1.trans j.1.symm))
      | inl e =>
        cases b with
        | inr t => exact False.elim (ne (r.1.trans s.1.symm))
        | inl d => exact congrArg Sum.inl (G.simple ne i.1 j.1 r.1 s.1)

def net (G : Net V E) (S : E → Prop) : Net (Vertex V E) (Edge V E) where
  I := inc G S
  ends := ends
  simple := simple
  cubic := by
    intro u a b i j ne
    cases u with
    | inr t => exact False.elim (ne (i.1.trans j.1.symm))
    | inl x =>
      obtain ⟨e,ie,rfl⟩ := source i
      obtain ⟨d,id,rfl⟩ := source j
      have diff : e ≠ d := fun h => ne (congrArg _ h)
      obtain ⟨s,is',es,ds,all⟩ := G.cubic ie id diff
      refine ⟨_,image S is',fun h => es (inj h),fun h => ds (inj h),?_⟩
      intro c k
      obtain ⟨m,im,rfl⟩ := source k
      rcases all m im with rfl|rfl|rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

theorem tip_leaf (G : Net V E) (S : E → Prop) (t : Tip V E) : (net G S).Leaf (.inr t) :=
  fun _ _ i j => i.1.trans j.1.symm

theorem old_leaf (S : E → Prop) (l : G.Leaf x) : (net G S).Leaf (.inl x) := by
  intro a b i j
  obtain ⟨e,ie,rfl⟩ := source i
  obtain ⟨d,id,rfl⟩ := source j
  exact congrArg _ (l _ _ ie id)

theorem cut (i : G.I x e) (h : S e) : (net G S).Join (.inl x) (.inr (x,e)) (.inr (x,e)) :=
  ⟨⟨rfl,i,h⟩,⟨rfl,i,h⟩,by simp⟩

theorem keep (j : G.Join x e y) (h : ¬S e) :
    (net G S).Join (.inl x) (.inl e) (.inl y) :=
  ⟨⟨j.left,h⟩,⟨j.right,h⟩,fun eq => j.ne (Sum.inl.inj eq)⟩

theorem rooted (conn : G.Connected) (openEdge : ∃ x e, G.I x e ∧ S e) :
    (net G S).Rooted := by
  rintro P part ⟨v,lv,pv⟩
  apply Classical.byContradiction
  intro no
  have ordinary : ∀ x e, P (.inl x) → G.I x e → ¬S e := by
    intro x e px i h
    have j := cut i h
    exact no ⟨_,⟨_,j.right⟩,part ⟨_,j⟩ px,tip_leaf _ _ _⟩
  cases v with
  | inr t => exact no ⟨_,lv,pv,tip_leaf _ _ _⟩
  | inl x =>
    obtain ⟨a,i⟩ := lv
    obtain ⟨e,ix,_⟩ := source i
    have closed : G.Part (fun v => P (.inl v)) := by
      rintro p q ⟨d,j⟩ pp
      exact part ⟨_,keep j (ordinary p d pp j.left)⟩ pp
    obtain ⟨z,d,iz,h⟩ := openEdge
    exact ordinary z d (conn _ ⟨x,⟨e,ix⟩,pv⟩ closed z ⟨d,iz⟩) iz h

def Untouched (G : Net V E) (S : E → Prop) (x : V) := ∀ e, G.I x e → ¬ S e

theorem untouched (h : ¬(net G S).Marked (.inl x)) : Untouched G S x :=
  fun _ i s => h ⟨_,⟨_,cut i s⟩,tip_leaf _ _ _⟩

theorem preserve_close (hx : Untouched G S x) (hy : Untouched G S y) (h : G.Close x y) :
    (net G S).Close (.inl x) (.inl y) := by
  rcases h with rfl|⟨e,j⟩|⟨z,⟨e,j⟩,⟨d,k⟩⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨_,keep j (hx e j.left)⟩)
  · exact .inr (.inr ⟨_,⟨_,keep j (hx e j.left)⟩,⟨_,keep k (hy d k.right)⟩⟩)

#print axioms rooted
end Network.Net.Split
end

/- 99. Network/Cut.lean -/
section
/-!
If deleting a set of edges leaves the resistance unchanged, preserve
their ordinary colors and protect their endpoints. This is first proved
in the cubic network with leaves. Optimality off the set is expressed
by omitting incidences in the properness test, keeping the cost function.
-/
namespace Network.Net
variable {V E : Type} (G : Net V E) (S : E → Prop) (M : Catalog E)

def ProperAway (f : Paint E) := ∀ ⦃x e d a⦄, G.I x e → G.I x d → ¬S e → ¬S d →
    f e = some a → f d = some a → e = d

def OffOptimal (f : Paint E) := ∀ g, G.ProperAway S g → M.cost f ≤ M.cost g

variable {G S M} {f : Paint E}

theorem OffOptimal.ordinary (opt : G.OffOptimal S M f) (p : G.Proper f) :
    ∀ e, S e → f e ≠ none := by
  intro e h b
  let g := put f e (some .X)
  have onE : g e = some .X := put_at _ _ _
  have off : ∀ d, ¬S d → g d = f d :=
    fun d n => put_off (fun eq : d = e => n (eq.symm ▸ h)) f _
  have pg : G.ProperAway S g := by
    intro x a d c ia id na nd ha hd
    exact p ia id ((off a na).symm.trans ha) ((off d nd).symm.trans hd)
  have sub : M.blanks g ⊆ M.blanks f := by
    intro d m
    have k := M.blank.mp m
    by_cases he : d = e
    · exact M.blank.mpr (he.symm ▸ b)
    · exact M.blank.mpr ((put_off he f (some .X)).symm.trans k)
  exact Nat.not_le_of_lt (Lists.strict (M.nodup_blanks g) sub (M.blank.mpr b)
    (fun m => Option.some_ne_none _ (onE.symm.trans (M.blank.mp m)))) (opt g pg)

namespace Split

def supply (f : Paint E) : Paint (Edge V E) :=
  Sum.elim f (fun t => some ((f t.2).getD .X))

open Classical in
noncomputable def restore (S : E → Prop) (f : Paint E) (g : Paint (Edge V E)) : Paint E :=
  fun e => if S e then f e else g (.inl e)

variable {x y : V} {e d : E} {g : Paint (Edge V E)}

theorem supplied (ord : ∀ a, S a → f a ≠ none) (x : V) (e : E) :
    supply f (label S x e) = f e := by
  classical
  by_cases h : S e
  · rw [label,if_pos h]
    change some ((f e).getD .X) = f e
    cases he : f e with
    | none => exact False.elim (ord e h he)
    | some => rfl
  · rw [label,if_neg h]
    rfl

theorem proper (p : G.Proper f) (ord : ∀ a, S a → f a ≠ none) :
    (net G S).Proper (supply f) := by
  intro u a b c i j ha hb
  cases u with
  | inr t => exact tip_leaf G S t _ _ i j
  | inl v =>
    obtain ⟨e,ie,rfl⟩ := source i
    obtain ⟨d,id,rfl⟩ := source j
    rw [supplied ord] at ha hb
    exact congrArg _ (p ie id ha hb)

theorem minimum (N : Catalog V) (p : G.Proper f) (opt : G.OffOptimal S M f) :
    (net G S).Minimum (M.sum (N.product M)) (supply f) ∧
    (M.sum (N.product M)).cost (supply f) = M.cost f := by
  have same : (M.sum (N.product M)).cost (supply f) = M.cost f := by
    have all : ∀ t : Tip V E, supply f (.inr t) ≠ none :=
      fun t => Option.some_ne_none ((f t.2).getD .X)
    rw [Catalog.cost_sum,(N.product M).no_blanks _ all,Nat.add_zero]
    rfl
  refine ⟨⟨proper p (opt.ordinary p),?_⟩,same⟩
  intro g pg
  have off : G.ProperAway S (fun e => g (.inl e)) := by
    intro x a d c ia id na nd ha hd
    exact Sum.inl.inj (@pg (.inl x) (.inl a) (.inl d) c ⟨ia,na⟩ ⟨id,nd⟩ ha hd)
  rw [same,Catalog.cost_sum]
  exact Nat.le_trans (opt _ off) (Nat.le_add_right _ _)

theorem saved (h : S e) : restore S f g e = f e := by
  classical
  exact if_pos h

theorem at_vertex (ord : ∀ a, S a → f a ≠ none)
    (pin : (net G S).Pinned (supply f) g) (i : G.I x e) :
    restore S f g e = g (label S x e) := by
  classical
  by_cases h : S e
  · have k := supplied ord x e
    rw [label,if_pos h] at k
    rw [saved h,label,if_pos h]
    exact k.symm.trans (pin (cut i h).right (tip_leaf _ _ _)).symm
  · rw [restore,if_neg h,label,if_neg h]

theorem blank (ord : ∀ a, S a → f a ≠ none) (b : restore S f g e = none) :
    ¬S e ∧ g (.inl e) = none := by
  classical
  have n : ¬S e := fun h => ord e h ((saved h).symm.trans b)
  exact ⟨n, (if_neg n : restore S f g e = _).symm.trans b⟩

theorem on_border (ord : ∀ a, S a → f a ≠ none) (pg : (net G S).Packing g)
    (b : restore S f g e = none) (i : G.I x e) : Untouched G S x := by
  obtain ⟨n,a⟩ := blank ord b
  exact untouched (pg.2 (.inl e) a (.inl x) ⟨i,n⟩).2.1

theorem restored (ord : ∀ a, S a → f a ≠ none) (pg : (net G S).Packing g)
    (pin : (net G S).Pinned (supply f) g) : G.Packing (restore S f g) := by
  refine ⟨?_,?_⟩
  · intro x e d c i j he hd
    rw [at_vertex ord pin i] at he
    rw [at_vertex ord pin j] at hd
    exact inj (@pg.1 (.inl x) _ _ c (image S i) (image S j) he hd)
  intro e b x i
  obtain ⟨n,a⟩ := blank ord b
  obtain ⟨leaf,mark,sep⟩ := pg.2 (.inl e) a (.inl x) ⟨i,n⟩
  have free := untouched mark
  refine ⟨fun l => leaf (old_leaf S l),?_,?_⟩
  · rintro ⟨y,⟨d,j⟩,l⟩
    exact mark ⟨_,⟨_,keep j (free d j.left)⟩,old_leaf S l⟩
  intro d b' ne y j h
  obtain ⟨n',a'⟩ := blank ord b'
  exact sep (.inl d) a' (fun eq => ne (Sum.inl.inj eq)) (.inl y) ⟨j,n'⟩
    (preserve_close free (on_border ord pg b' j) h)

theorem cost (ord : ∀ a, S a → f a ≠ none) (N : Catalog V) (M : Catalog E)
    (g : Paint (Edge V E)) : M.cost (restore S f g) ≤ (M.sum (N.product M)).cost g := by
  have sub : M.blanks (restore S f g) ⊆ M.blanks (fun e => g (.inl e)) :=
    fun _ h => M.blank.mpr (blank ord (M.blank.mp h)).2
  rw [Catalog.cost_sum]
  exact Nat.le_trans (Lists.size (M.nodup_blanks _) sub).1 (Nat.le_add_right _ _)

theorem fixed (test : CheckedTable) (N : Catalog V)
    (conn : G.Connected) (openEdge : ∃ x e, G.I x e ∧ S e)
    (p : G.Proper f) (opt : G.OffOptimal S M f) :
    ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f ∧ (∀ e, S e → g e = f e) ∧
      ∀ ⦃x d e⦄, G.I x d → G.I x e → S d → g e ≠ none := by
  have ord := opt.ordinary p
  obtain ⟨min,same⟩ := minimum N p opt
  have solve := Rooted.solve test (N.sum (N.product M)) (M.sum (N.product M))
    (rooted conn openEdge)
  obtain ⟨g,pg,c,pin⟩ := solve _ min
  rw [same] at c
  exact ⟨_,restored ord pg pin,Nat.le_trans (cost ord N M g) c,fun _ h => saved h,
    fun _ _ _ j i h b => on_border ord pg b i _ j h⟩

#print axioms fixed
end Split
end Network.Net
end

/- 100. Network/Strong.lean -/
section
/-! After a set of edges is split, select at most one marked vertex per
component. The original distances between blank edges survive putting
the edges back with exactly the prescribed ordinary colors. -/
namespace Network.Net
variable {V E : Type} {G : Net V E} {S : E → Prop} {U P : V → Prop}
  {M : Catalog E} {f : Paint E} {x y : V} {e : E}

def PartOff (G : Net V E) (S : E → Prop) (P : V → Prop) :=
  ∀ ⦃x y d⦄, G.I x d → G.I y d → ¬S d → P x → P y

def Designated (G : Net V E) (S : E → Prop) (U : V → Prop) :=
  ∀ x, U x → (G.Marked x ∨ ∃ e, G.I x e ∧ S e) ∧
    ∀ y, U y → x ≠ y → ∃ P : V → Prop, G.PartOff S P ∧ P x ∧ ¬P y

namespace Split

def targets (U : V → Prop) : Vertex V E → Prop := Sum.elim U (fun _ => False)
def side (P : V → Prop) : Vertex V E → Prop := Sum.elim P (fun t => P t.1)

theorem part (p : G.PartOff S P) : (net G S).Part (side P) := by
  rintro u v ⟨e,j⟩
  cases e with
  | inl d =>
    obtain ⟨a,rfl,ia,na⟩ := old j.left
    obtain ⟨b,rfl,ib,_⟩ := old j.right
    exact p ia ib na
  | inr t =>
    rcases (fresh j.left).2.2 with rfl|rfl <;>
      rcases (fresh j.right).2.2 with rfl|rfl <;> exact id

theorem separated (sel : G.Designated S U) : (net G S).Separated (targets U) := by
  intro u _ a
  cases u with
  | inr t => exact False.elim a
  | inl x =>
    obtain ⟨mark,apart⟩ := sel _ a
    constructor
    · have tip : ∀ e, G.I x e → S e → (net G S).Marked (.inl x) :=
        fun _ i h => ⟨_,⟨_,cut i h⟩,tip_leaf _ _ _⟩
      rcases mark with ⟨y,⟨d,j⟩,leaf⟩|⟨e,i,s⟩
      · by_cases s : S d
        · exact tip d j.left s
        exact ⟨_,⟨_,keep j s⟩,old_leaf S leaf⟩
      exact tip e i s
    intro v _ b ne
    cases v with
    | inr t => exact False.elim b
    | inl y =>
      obtain ⟨P,p,h,k⟩ := apart y b (fun eq => ne (congrArg Sum.inl eq))
      exact ⟨_,part p,h,k⟩

theorem strong (test : CheckedTable) (N : Catalog V) (sel : G.Designated S U)
    (conn : G.Connected) (openEdge : ∃ x e, G.I x e ∧ S e)
    (p : G.Proper f) (opt : G.OffOptimal S M f) :
    ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f ∧ (∀ e, S e → g e = f e) ∧
      (∀ ⦃x d e⦄, G.I x d → G.I x e → S d → g e ≠ none) ∧ ∀ x, U x → G.Avoid x g := by
  have ord := opt.ordinary p
  obtain ⟨mf,same⟩ := minimum N p opt
  obtain ⟨g,pg,le,pin,av⟩ := Rooted.targeted test (N.sum (N.product M)) (M.sum (N.product M))
    (rooted conn openEdge) (separated sel) _ mf.1
  have kept := pin (mf.2 _ pg.1)
  rw [same] at le
  refine ⟨_,restored ord pg kept,Nat.le_trans (cost ord N M g) le,fun _ h => saved h,
    fun _ _ _ j i h b => on_border ord pg b i _ j h,?_⟩
  intro x ux e b y i
  obtain ⟨n,a⟩ := blank ord b
  have z := av (.inl x) ux (d := .inl e) a (.inl y) ⟨i,n⟩
  exact ⟨fun eq => z.1 (congrArg Sum.inl eq),
    fun ⟨_,j⟩ => z.2 ⟨_,keep j (on_border ord pg b i _ j.left)⟩⟩

#print axioms strong
end Split
end Network.Net
end

/- 101. Network/Subcubic.lean -/
section
/-!
The public graph model. All labels are real. The list at a vertex is
the list of incident edges in any order. Every edge has exactly two
distinct endpoints, the graph is simple and all degrees are at most
three. Vertex and edge catalogs in the theorems supply finiteness.
-/
namespace Network
open Packing.Local

structure Subcubic (V E : Type) where
  row : V → List E
  distinct : ∀ x, (row x).Nodup
  degree : ∀ x, (row x).length ≤ 3
  ends : ∀ e, ∃ x y, x ≠ y ∧ e ∈ row x ∧ e ∈ row y ∧
    ∀ z, e ∈ row z → z = x ∨ z = y
  simple : ∀ ⦃x y e d⦄, x ≠ y → e ∈ row x → e ∈ row y → d ∈ row x → d ∈ row y → e = d

namespace Subcubic
variable {V E : Type} (G : Subcubic V E)

def Cubic := ∀ x, (G.row x).length = 3
def Adj (x y : V) := ∃ e, e ∈ G.row x ∧ e ∈ G.row y ∧ x ≠ y
def Close (x y : V) := x = y ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y
def Connected := ∀ P : V → Prop, (∃ x, P x) →
  (∀ ⦃x y⦄, G.Adj x y → P x → P y) → ∀ x, P x

def Isomorphic (n : Nat) (g : Graph) := ∃ v : Nat → V,
  (∀ ⦃i j⦄, i < n → j < n → v i = v j → i = j) ∧
  (∀ x, ∃ i, i < n ∧ v i = x) ∧
  (∀ ⦃i j⦄, i < n → j < n → (G.Adj (v i) (v j) ↔ edge i j ∈ g))

def Petersen := G.Isomorphic 10 P
def Tietze := G.Isomorphic 12 T
def Exceptional := G.Petersen ∨ G.Tietze

/-- Equal ordinary colors cannot meet. -/
def Proper (f : Paint E) :=
  ∀ ⦃x e d a⦄, e ∈ G.row x → d ∈ G.row x → f e = some a → f d = some a → e = d

/-- Special edges have all endpoints at pairwise distance at least
three across distinct edges, in the original graph. -/
def Packing (f : Paint E) := G.Proper f ∧
  ∀ ⦃e d⦄, f e = none → f d = none → e ≠ d →
    ∀ ⦃x y⦄, e ∈ G.row x → d ∈ G.row y → ¬G.Close x y

def FullEnds (f : Paint E) := ∀ ⦃e x⦄, f e = none → e ∈ G.row x → (G.row x).length = 3

def Optimal (M : Catalog E) (f : Paint E) := ∀ g, G.Proper g → M.cost f ≤ M.cost g

abbrev Tip (V : Type) := V × Fin 3
abbrev Vert (V : Type) := V ⊕ Tip V
abbrev Label (V E : Type) := E ⊕ Tip V
def tips (N : Catalog V) := N.product (Catalog.fin 3)

def spare (x : V) := (Catalog.fin 3).all.take (3-(G.row x).length)

def padded (x : V) : List (Label V E) :=
  (G.row x).map Sum.inl ++ (G.spare x).map fun i => Sum.inr (x,i)

def inc : Vert V → Label V E → Prop
  | .inl x, e => e ∈ G.padded x
  | .inr t, e => e = .inr t ∧ t.2 ∈ G.spare t.1

variable {G} {x y z : V} {e d : E} {s t : Tip V} {u v : Vert V} {a b : Label V E}

@[simp] theorem original : G.inc (.inl x) (.inl e) ↔ e ∈ G.row x := by simp [inc,padded]
@[simp] theorem port : G.inc (.inl x) (.inr t) ↔ x = t.1 ∧ t.2 ∈ G.spare x := by
  obtain ⟨z,i⟩ := t
  simp [inc,padded]
  exact and_comm

theorem spare_len (G : Subcubic V E) (x : V) :
    (G.spare x).length = 3-(G.row x).length := by
  have bound : 3-(G.row x).length ≤ 3 := by omega
  simp [spare,Catalog.fin,Nat.min_eq_left bound]

theorem padded_len (G : Subcubic V E) (x : V) : (G.padded x).length = 3 := by
  simp [padded,spare_len,Nat.add_sub_of_le (G.degree x)]

theorem padded_distinct (G : Subcubic V E) (x : V) : (G.padded x).Nodup := by
  have sd : (G.spare x).Nodup := (Catalog.fin 3).nodup.sublist (List.take_sublist _ _)
  refine List.nodup_append.mpr ⟨Lists.map_inj (fun _ _ => Sum.inl.inj) (G.distinct x),
    Lists.map_inj (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2) sd,?_⟩
  intro u hu v hv
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
  intro h
  contradiction

theorem on_old (h : G.inc u (.inl e)) : ∃ x, u = .inl x ∧ e ∈ G.row x := by
  cases u with
  | inl x => exact ⟨_,rfl,original.mp h⟩
  | inr t => exact False.elim (by have k := h.1; contradiction)

theorem on_new (h : G.inc u (.inr t)) :
    t.2 ∈ G.spare t.1 ∧ (u = .inl t.1 ∨ u = .inr t) := by
  cases u with
  | inl x =>
    obtain ⟨eq,k⟩ := port.mp h
    exact ⟨eq ▸ k,.inl (congrArg Sum.inl eq)⟩
  | inr s =>
    have st := Sum.inr.inj h.1
    subst s
    exact ⟨h.2,.inr rfl⟩

theorem new_leaf (h : G.inc (.inr t) a) (k : G.inc (.inr t) b) : a = b :=
  h.1.trans k.1.symm

theorem both_old (ne : u ≠ v) (h : G.inc u a) (k : G.inc v a)
    (i : G.inc u b) (j : G.inc v b) : a = b := by
  cases u with
  | inr _ => exact new_leaf h i
  | inl x =>
    cases v with
    | inr _ => exact new_leaf k j
    | inl y =>
      have xy : x ≠ y := fun eq => ne (congrArg Sum.inl eq)
      cases a with
      | inr t => exact False.elim (xy ((port.mp h).1.trans (port.mp k).1.symm))
      | inl e =>
        cases b with
        | inr t => exact False.elim (xy ((port.mp i).1.trans (port.mp j).1.symm))
        | inl d =>
          exact congrArg Sum.inl (G.simple xy (original.mp h) (original.mp k)
            (original.mp i) (original.mp j))

theorem ends_inc (h : G.inc u a) :
    ∃ v, u ≠ v ∧ G.inc v a ∧ ∀ w, G.inc w a → w = u ∨ w = v := by
  cases a with
  | inl e =>
    obtain ⟨x,y,ne,ix,iy,all⟩ := G.ends e
    have total : ∀ w, G.inc w (.inl e) → w = .inl x ∨ w = .inl y := by
      intro w i
      obtain ⟨z,rfl,m⟩ := on_old i
      exact (all _ m).imp (congrArg Sum.inl) (congrArg Sum.inl)
    rcases total _ h with rfl|rfl
    · exact ⟨_,fun k => ne (Sum.inl.inj k),original.mpr iy,total⟩
    · exact ⟨_,fun k => ne (Sum.inl.inj k.symm),original.mpr ix,fun _ i => (total _ i).symm⟩
  | inr t =>
    obtain ⟨m,rfl|rfl⟩ := on_new h
    · exact ⟨.inr t,by simp,⟨rfl,m⟩,fun _ i => (on_new i).2⟩
    · exact ⟨.inl t.1,by simp,port.mpr ⟨rfl,m⟩,fun _ i => (on_new i).2.symm⟩

theorem cubic_inc (i : G.inc u a) (j : G.inc u b) (ne : a ≠ b) :
    ∃ c, G.inc u c ∧ a ≠ c ∧ b ≠ c ∧ ∀ t, G.inc u t → t = a ∨ t = b ∨ t = c := by
  cases u with
  | inr t => exact False.elim (ne (new_leaf i j))
  | inl x =>
    have len := G.padded_len x
    have nd := G.padded_distinct x
    simp only [inc] at i j ⊢
    generalize G.padded x = row at len nd i j ⊢
    match row with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
    | [d,e,f] =>
      simp at nd i j ⊢
      grind

def pad (G : Subcubic V E) : Net (Vert V) (Label V E) where
  I := G.inc
  ends := ends_inc
  simple := both_old
  cubic := cubic_inc

end Subcubic
end Network
end

/- 102. Network/PadGeometry.lean -/
section
/-! Geometry of the leaf completion. -/
namespace Network.Subcubic
open Packing.Local
variable {V E : Type} {G : Subcubic V E} {x y : V} {e : E} {t : Tip V} {v : Vert V}

theorem live (G : Subcubic V E) (x : V) : G.pad.Live (.inl x) := by
  have ne : G.padded x ≠ [] := fun h => by have := G.padded_len x; simp [h] at this
  obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨a,m⟩

theorem tip_leaf (G : Subcubic V E) (t : Tip V) : G.pad.Leaf (.inr t) :=
  fun _ _ => new_leaf

theorem attached (h : t.2 ∈ G.spare t.1) :
    G.pad.Join (.inl t.1) (.inr t) (.inr t) :=
  ⟨port.mpr ⟨rfl,h⟩,⟨rfl,h⟩,by simp⟩

theorem old_adj : G.pad.Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨a,i,j,k⟩
    have ne : x ≠ y := fun h => k (congrArg Sum.inl h)
    cases a with
    | inl e => exact ⟨e,original.mp i,original.mp j,ne⟩
    | inr t => exact False.elim (ne ((port.mp i).1.trans (port.mp j).1.symm))
  · rintro ⟨a,i,j,k⟩
    exact ⟨.inl a,original.mpr i,original.mpr j,fun h => k (Sum.inl.inj h)⟩

theorem old_close : G.pad.Close (.inl x) (.inl y) ↔ G.Close x y := by
  constructor
  · rintro (eq|a|⟨u,p,q⟩)
    · exact .inl (Sum.inl.inj eq)
    · exact .inr (.inl (old_adj.mp a))
    cases u with
    | inl z => exact .inr (.inr ⟨z,old_adj.mp p,old_adj.mp q⟩)
    | inr t =>
      obtain ⟨e,j⟩ := p
      obtain ⟨d,k⟩ := q
      have ed := G.tip_leaf t _ _ j.right k.left
      subst d
      exact .inl (Sum.inl.inj (k.unique j.rev))
  · rintro (rfl|a|⟨z,p,q⟩)
    · exact .inl rfl
    · exact .inr (.inl (old_adj.mpr a))
    · exact .inr (.inr ⟨_,old_adj.mpr p,old_adj.mpr q⟩)

theorem connected (conn : G.Connected) : G.pad.Connected := by
  intro P start step y hy
  have reach : ∀ x, P (.inl x) := by
    refine conn (fun v => P (.inl v)) ?_ (fun _ _ a => step (old_adj.mpr a))
    obtain ⟨x,⟨e,i⟩,h⟩ := start
    cases x with
    | inl x => exact ⟨x,h⟩
    | inr t =>
      change G.inc (.inr t) e at i
      exact ⟨_,step ⟨_,(attached i.2).rev⟩ h⟩
  cases y with
  | inl x => exact reach _
  | inr t =>
    obtain ⟨e,i⟩ := hy
    change G.inc (.inr t) e at i
    exact step ⟨_,attached i.2⟩ (reach t.1)

theorem full (notMarked : ¬G.pad.Marked (.inl x)) : (G.row x).length = 3 := by
  have emp : G.spare x = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i m
    have j : G.pad.Join (.inl x) (.inr (x,i)) (.inr (x,i)) :=
      attached (t := (x,i)) m
    exact notMarked ⟨_,⟨_,j⟩,G.tip_leaf _⟩
  have len := G.spare_len x
  have le := G.degree x
  rw [emp,List.length_nil] at len
  omega

def unpad : Vert V → V
  | .inl x => x
  | .inr t => t.1

theorem old_nonleaf (h : ¬G.pad.Leaf v) : (Sum.inl (unpad v) : Vert V) = v := by
  cases v with
  | inl x => rfl
  | inr t => exact False.elim (h (G.tip_leaf _))

theorem core_iso {n : Nat} {g : Graph} (conn : G.Connected) (U : G.pad.Model n g)
    (fi : Packing.Local.full n g = true) (pos : 0 < n) : G.Isomorphic n g := by
  have no : ∀ i, i < n → (Sum.inl (unpad (U.v i)) : Vert V) = U.v i :=
    fun _ hi => old_nonleaf
      (U.saturated hi (List.all_eq_true.mp fi _ (List.mem_range.mpr hi))).2.1
  refine ⟨fun i => unpad (U.v i),?_,?_,?_⟩
  · intro i j hi hj h
    exact U.inj hi hj ((no i hi).symm.trans ((congrArg Sum.inl h).trans (no j hj)))
  · intro x
    obtain ⟨i,hi,eq⟩ := U.whole fi pos (connected conn) _ (G.live x)
    exact ⟨i,hi,congrArg unpad eq⟩
  · intro i j hi hj
    rw [←old_adj,no i hi,no j hj]
    exact ⟨U.reflect fi hi hj,U.preserve hi hj⟩

theorem pad_model {n : Nat} {g : Graph} (h : G.Isomorphic n g) : Nonempty (G.pad.Model n g) := by
  obtain ⟨v,inj,_,adj⟩ := h
  exact ⟨fun i => .inl (v i),fun _ _ hi hj eq => inj hi hj (Sum.inl.inj eq),
    fun _ _ hi hj e => old_adj.mpr ((adj hi hj).mpr e)⟩

theorem exception_iff (conn : G.Connected) : G.pad.Exceptional ↔ G.Exceptional := by
  constructor
  · rintro (hp|ht)
    · obtain ⟨U⟩ := hp
      exact .inl (core_iso conn U fullP (by decide))
    · obtain ⟨U⟩ := ht
      exact .inr (core_iso conn U fullT (by decide))
  · exact fun h => h.imp pad_model pad_model

#print axioms exception_iff
end Network.Subcubic
end

/- 103. Packing/Exceptions.lean -/
section
/-! The named graphs have no pair of edges at line-graph distance
four. A direct search with one common bit for the single possible
special edge gives both negative results. The kernel performs all
finite evaluations. -/
namespace Packing.Local

def IsPacking (g : Graph) (f : Edge → Nat) : Prop :=
  (∀ e ∈ g, f e < 4) ∧ ∀ e ∈ g, ∀ d ∈ g, e ≠ d →
    pairOK g (e,f e) (d,f d) = true

def smallDiameter (g : Graph) : Bool :=
  g.all fun e => g.all fun d => !(pairOK g (e,3) (d,3))

def slot (e : Edge) (c : Nat) : Nat := if c == 3 then 8 else ink (e,c)

theorem slots {g : Graph} {f : Edge → Nat} (ok : IsPacking g f)
    (diam : smallDiameter g = true) {e d : Edge} (he : e ∈ g) (hd : d ∈ g) (ne : e ≠ d) :
    Clear (slot e (f e)) (slot d (f d)) := by
  have x := ok.1 e he
  have y := ok.1 d hd
  have h := ok.2 e he d hd ne
  have short := List.all_eq_true.mp (List.all_eq_true.mp diam e he) d hd
  have diff : f e ≠ f d ∨ disjoint e d = true := by
    by_cases eq : f e = f d
    · by_cases is : f d = 3
      · simp only [eq,is] at h
        simp [h] at short
      exact .inr (by simpa [pairOK,eq,is] using h)
    exact .inl eq
  clear h
  have eights : ∀ i, (8 : Nat).testBit i = true ↔ 3 = i := by
    intro i
    rw [show (8:Nat) = 2^3 by decide,Nat.testBit_two_pow]
    simp
  simp only [disjoint,touches,Bool.not_eq_true',Bool.or_eq_false_iff,beq_eq_false_iff_ne] at diff
  rw [Clear.iff]
  intro i ei di
  by_cases a : f e = 3
  · by_cases b : f d = 3
    · have h := ok.2 e he d hd ne
      simp only [a,b] at h
      simp [h] at short
    simp [slot,a,eights] at ei
    simp [slot,b,bit] at di
    omega
  simp [slot,a,bit] at ei
  by_cases b : f d = 3
  · simp [slot,b,eights] at di
    omega
  simp [slot,b,bit] at di
  omega

def tryEdges : Graph → Nat → Bool
  | [], _ => true
  | e :: rest, used => (List.range 4).any fun a =>
    (slot e a &&& used) == 0 && tryEdges rest (used ||| slot e a)

theorem accepts {g : Graph} {f : Edge → Nat} (ok : IsPacking g f)
    (diam : smallDiameter g = true) (todo : Graph) (used : Nat)
    (sub : ∀ e ∈ todo, e ∈ g)
    (avail : ∀ e ∈ todo, Clear (slot e (f e)) used)
    (nd : todo.Nodup) : tryEdges todo used = true := by
  induction todo generalizing used with
  | nil => rfl
  | cons e todo ih =>
    have eg := sub e (by simp)
    rw [tryEdges,List.any_eq_true]
    refine ⟨f e,List.mem_range.mpr (ok.1 e eg),?_⟩
    rw [Bool.and_eq_true,beq_iff_eq]
    obtain ⟨hn,nd'⟩ := List.nodup_cons.mp nd
    refine ⟨avail e (by simp),ih _ (fun x hx => sub x (.tail _ hx)) ?_ nd'⟩
    intro x hx
    exact clear_or.mpr ⟨avail _ (.tail _ hx),slots ok diam (sub x (.tail _ hx)) eg
      (fun eq => hn (eq ▸ hx))⟩

theorem refute (g order : Graph) (nd : order.Nodup)
    (sub : ∀ e ∈ order, e ∈ g) (diam : smallDiameter g = true)
    (no : tryEdges order 0 = false) : ¬ ∃ f, IsPacking g f := by
  rintro ⟨f,ok⟩
  have yes := accepts ok diam order 0 sub (by simp [Clear]) nd
  rw [no] at yes
  contradiction

set_option maxRecDepth 32768
set_option maxHeartbeats 300000000

theorem petersen : ¬ ∃ f, IsPacking P f := by
  apply refute P (sortEdges P)
  · decide +kernel
  · exact fun e h => List.contains_iff_mem.mp
      (List.all_eq_true.mp (show (sortEdges P).all P.contains = true by decide +kernel) e h)
  · decide +kernel
  · decide +kernel

-- Visit the expanded triangle first to shorten the search.
def Torder : Graph :=
  [(10,11),(0,10),(0,11),(0,1),(4,10),(1,7),(1,2),(4,8),(3,4),
   (2,3),(3,6),(6,7),(7,8),(5,6),(5,11),(8,9),(5,9),(2,9)]

theorem tietze : ¬ ∃ f, IsPacking T f := by
  apply refute T Torder
  · decide +kernel
  · exact fun e h => List.contains_iff_mem.mp
      (List.all_eq_true.mp (show Torder.all T.contains = true by decide +kernel) e h)
  · decide +kernel
  · decide +kernel

#print axioms petersen
#print axioms tietze
end Packing.Local
end

/- 104. Network/Obstruction.lean -/
section
/-!
A packing on a host graph would restrict to any copy of a named
graph. This connects the negative edge-list calculations to the
incidence model. No degree condition is needed on special endpoints.
-/
namespace Packing.Local

def normal (n : Nat) (g : Graph) :=
  g.all fun e => decide (e.1 < e.2 ∧ e.2 < n)

theorem normalP : normal 10 P = true := by decide +kernel
theorem normalT : normal 12 T = true := by decide +kernel

end Packing.Local

namespace Network.Net
open Packing.Local

variable {V E : Type} (G : Net V E)

/-- Three matchings and separation of the fourth color, with no
maximal-degree or minimum-cardinality hypothesis. -/
def Distant (f : Paint E) := G.Proper f ∧
  ∀ ⦃e d⦄, f e = none → f d = none → e ≠ d → G.Far e d

variable {G} {f : Paint E} {x y : V} {e d : E}

theorem Packing.distant (p : G.Packing f) : G.Distant f :=
  ⟨p.1,fun _ _ h k ne _ i => (p.2 _ h _ i).2.2 _ k ne⟩

def digit : Option Hue → Nat
  | .some .X => 0
  | .some .Y => 1
  | .some .Z => 2
  | .none => 3

theorem digit_inj : Function.Injective digit := by
  rintro (_|(_|_|_)) (_|(_|_|_)) <;> simp [digit]

theorem digit_lt (t) : digit t < 4 := by
  rcases t with _|(_|_|_) <;> decide

namespace Model
variable {n : Nat} {g : Graph} {s t : Edge} {i j : Nat}
  (U : G.Model n g)

theorem valid (ng : normal n g = true) (hs : s ∈ g) : s.1 < s.2 ∧ s.2 < n :=
  of_decide_eq_true (List.all_eq_true.mp ng _ hs)

theorem ends_lt (ng : normal n g = true) (hs : s ∈ g) (m : i ∈ Packing.Local.ends s) :
    i < n := by
  obtain ⟨a,b⟩ := valid ng hs
  rcases mem_ends.mp m with rfl|rfl <;> omega

def Realizes (s : Edge) (e : E) := G.Join (U.v s.1) e (U.v s.2)

theorem actual (ng : normal n g = true) (hs : s ∈ g) : ∃ e, U.Realizes s e := by
  obtain ⟨a,b⟩ := valid ng hs
  have he : edge s.1 s.2 ∈ g := by rw [edge,if_pos (Nat.le_of_lt a)]; exact hs
  exact U.preserve (Nat.lt_trans a b) b he

theorem far2_of (hi : i < n) (hj : j < n) (ne : U.v i ≠ U.v j)
    (no : ¬ G.Adj (U.v i) (U.v j)) : far2 g i j = true := by
  simp [far2]
  exact ⟨fun h => ne (congrArg _ h),fun h => no (U.preserve hi hj h)⟩

theorem far3_of (ng : normal n g = true) (hi : i < n) (hj : j < n)
    (no : ¬G.Close (U.v i) (U.v j)) : far3 g i j = true := by
  rw [far3,Bool.and_eq_true,List.all_eq_true]
  refine ⟨U.far2_of hi hj (fun h => no (.inl h)) (fun a => no (.inr (.inl a))),?_⟩
  intro r hr
  rw [Bool.or_eq_true,Bool.not_eq_true']
  by_cases h : touches r i = true
  · right
    apply List.all_eq_true.mpr
    intro k hk
    have close : U.v i = U.v k ∨ G.Adj (U.v i) (U.v k) := by
      obtain ⟨e,z⟩ := U.actual ng hr
      have jn : G.Join (U.v r.1) e (U.v r.2) := z
      rcases mem_ends.mp (touched.mp h) with rfl|rfl <;> rcases mem_ends.mp hk with rfl|rfl
      · exact .inl rfl
      · exact .inr ⟨_,jn⟩
      · exact .inr ⟨_,jn.rev⟩
      · exact .inl rfl
    apply U.far2_of (ends_lt ng hr hk) hj
    · intro eq
      rw [eq] at close
      exact no (close.imp_right Or.inl)
    · intro a
      rcases close with eq|b
      · rw [←eq] at a
        exact no (.inr (.inl a))
      · exact no (.inr (.inr ⟨_,b,a⟩))
  · exact .inl (Bool.eq_false_iff.mpr h)

variable {U}

theorem Realizes.inc (r : U.Realizes s e) (im : i ∈ Packing.Local.ends s) :
    G.I (U.v i) e := by
  rcases mem_ends.mp im with rfl|rfl
  · exact Join.left r
  · exact Join.right r

theorem Realizes.different (r : U.Realizes s e) (u : U.Realizes t d)
    (ng : normal n g = true) (hs : s ∈ g) (ht : t ∈ g) (ne : s ≠ t) : e ≠ d := by
  rintro rfl
  obtain ⟨a,b⟩ := valid ng hs
  obtain ⟨c,l⟩ := valid ng ht
  have h1 := Join.all r (Join.left u)
  have h2 := Join.all r (Join.right u)
  have st : t.1 = s.1 ∨ t.1 = s.2 :=
    h1.imp (U.inj (by omega) (by omega)) (U.inj (by omega) (by omega))
  have ts : t.2 = s.1 ∨ t.2 = s.2 :=
    h2.imp (U.inj (by omega) (by omega)) (U.inj (by omega) (by omega))
  exact ne (Prod.ext (by omega) (by omega))

theorem Realizes.check (r : U.Realizes s e) (u : U.Realizes t d)
    (ng : normal n g = true) (hs : s ∈ g) (ht : t ∈ g) (ne : s ≠ t) (p : G.Distant f) :
    pairOK g (s,digit (f e)) (t,digit (f d)) = true := by
  have diff := r.different u ng hs ht ne
  by_cases same : digit (f e) = digit (f d)
  · have eq := digit_inj same
    cases he : f e with
    | none =>
      have hd := eq.symm.trans he
      have far := p.2 he hd diff
      have test : ((Packing.Local.ends s).all fun i =>
          (Packing.Local.ends t).all fun j => far3 g i j) = true :=
        List.all_eq_true.mpr (fun i hi => List.all_eq_true.mpr fun j hj =>
          U.far3_of ng (ends_lt ng hs hi) (ends_lt ng ht hj) (far _ (r.inc hi) _ (u.inc hj)))
      rw [hd]
      exact test
    | some a =>
      have hd := eq.symm.trans he
      have dis : disjoint s t = true :=
        apart_edges (fun _ hi hj => diff (p.1 (r.inc hi) (u.inc hj) he hd))
      cases a <;> simp [hd,digit,pairOK,dis]
  · simp [pairOK,same]

theorem pull (U : G.Model n g) (ng : normal n g = true) (p : G.Distant f) :
    ∃ a, IsPacking g a := by
  classical
  let a := fun s => if h : s ∈ g then digit (f (Classical.choose (U.actual ng h))) else 0
  refine ⟨a,?_,?_⟩
  · intro s hs
    unfold a
    rw [dif_pos hs]
    exact digit_lt _
  · intro s hs t ht ne
    unfold a
    rw [dif_pos hs,dif_pos ht]
    exact (Classical.choose_spec (U.actual ng hs)).check
      (Classical.choose_spec (U.actual ng ht)) ng hs ht ne p

end Model

theorem Exceptional.obstruction (h : G.Exceptional) : ¬∃ f, G.Distant f := by
  rintro ⟨f,p⟩
  rcases h with hp|ht
  · obtain ⟨U⟩ := hp
    exact petersen (U.pull normalP p)
  · obtain ⟨U⟩ := ht
    exact tietze (U.pull normalT p)

#print axioms Exceptional.obstruction
end Network.Net
end

/- 105. Network/PadPaint.lean -/
section
/-!
The added pendant edges can all be colored at no cost. Restricting
a packing that avoids leaves and their neighbors enforces the
original degree-three condition.
-/
namespace Network.Subcubic

variable {V E : Type} {G : Subcubic V E}
  {f : Paint E} {g : Paint (Label V E)} {t : Tip V}

def trim (g : Paint (Label V E)) : Paint E := fun e => g (.inl e)

theorem proper_trim (p : G.pad.Proper g) : G.Proper (trim g) := by
  intro x e d a i j he hd
  exact Sum.inl.inj (@p (.inl x) (.inl e) (.inl d) a (original.mpr i) (original.mpr j) he hd)

theorem trim_dist (p : G.pad.Distant g) : G.Packing (trim g) := by
  refine ⟨proper_trim p.1,?_⟩
  intro e d he hd ne x y i j h
  exact p.2 he hd (fun eq => ne (Sum.inl.inj eq)) (.inl x) (original.mpr i) (.inl y)
    (original.mpr j) (old_close.mpr h)

theorem trim_ends (p : G.pad.Packing g) : G.FullEnds (trim g) := by
  intro e x h i
  exact full (p.2 (.inl e) h (.inl x) (original.mpr i)).2.1

theorem trim_cost (g : Paint (Label V E)) (M : Catalog E) (N : Catalog V) :
    M.cost (trim g) ≤ (M.sum (tips N)).cost g := by
  rw [Catalog.cost_sum]
  exact Nat.le_add_right _ _

def Extension (G : Subcubic V E) (f : Paint E) (g : Paint (Label V E)) :=
  G.pad.Proper g ∧ trim g = f

theorem start (p : G.Proper f) : ∃ g, G.Extension f g := by
  let h : Paint (Label V E) := Sum.elim f (fun _ => none)
  refine ⟨h,?_,rfl⟩
  intro u a b c i j ha hb
  cases a with
  | inr t => contradiction
  | inl e =>
    cases b with
    | inr t => contradiction
    | inl d =>
      obtain ⟨x,rfl,ix⟩ := on_old i
      exact congrArg Sum.inl (p ix (original.mp j) ha hb)

theorem fill_spare (pg : G.pad.Proper g) (ht : g (.inr t) = none) :
    ∃ a, G.pad.Proper (Net.put g (.inr t) (some a)) := by
  by_cases act : t.2 ∈ G.spare t.1
  · obtain ⟨a,free⟩ := Net.missing_at_hole (G := G.pad) (attached act).left ht
    refine ⟨a,pg.put_some ?_⟩
    intro u i d j ne
    rcases (on_new i).2 with rfl|rfl
    · exact free _ j
    · exact False.elim (ne (G.tip_leaf t _ _ j i))
  · exact ⟨Hue.X,pg.put_some (fun _ i => False.elim (act (on_new i).1))⟩

theorem extend (p : G.Proper f) (N : Catalog V) (M : Catalog E) :
    ∃ g, G.Extension f g ∧ (∀ t, g (.inr t) ≠ none) ∧ (M.sum (tips N)).cost g = M.cost f := by
  let W := M.sum (tips N)
  obtain ⟨u,hu⟩ := start p
  obtain ⟨⟨g,pg,agree⟩,best⟩ := minimize (fun a : {v // G.Extension f v} => W.cost a.val)
    ⟨u,hu⟩
  have closed : ∀ t, g (.inr t) ≠ none := by
    intro t ht
    obtain ⟨a,pa⟩ := fill_spare pg ht
    let z := Net.put g (.inr t) (some a)
    have tz : trim z = f := by
      rw [←agree]
      funext e
      exact Net.put_off (by simp) _ _
    have sub : W.blanks z ⊆ W.blanks g := by
      intro e he
      have h := W.blank.mp he
      by_cases eq : e = .inr t
      · exact W.blank.mpr (eq.symm ▸ ht)
      rw [show z e = g e from Net.put_off eq _ _] at h
      exact W.blank.mpr h
    have no : Sum.inr t ∉ W.blanks z := by simp [z]
    have lt : W.cost z < W.cost g := Lists.strict (W.nodup_blanks z) sub (W.blank.mpr ht) no
    exact Nat.not_le_of_lt lt (best ⟨z,pa,tz⟩)
  refine ⟨g,⟨pg,agree⟩,closed,?_⟩
  rw [Catalog.cost_sum,(tips N).no_blanks _ closed,Nat.add_zero]
  exact congrArg M.cost agree

theorem extension_distant (p : G.Packing f) (h : G.Extension f g)
    (good : ∀ t, g (.inr t) ≠ none) : G.pad.Distant g := by
  refine ⟨h.1,?_⟩
  intro a b ha hb ne x i y j close
  cases a with
  | inr t => exact good t ha
  | inl e =>
    cases b with
    | inr t => exact good t hb
    | inl d =>
      obtain ⟨u,rfl,mu⟩ := on_old i
      obtain ⟨v,rfl,mv⟩ := on_old j
      have he : f e = none := by rw [←h.2]; exact ha
      have hd : f d = none := by rw [←h.2]; exact hb
      exact p.2 he hd (fun eq => ne (congrArg Sum.inl eq)) mu mv (old_close.mp close)

theorem obstruction (N : Catalog V) (M : Catalog E) (conn : G.Connected) (ex : G.Exceptional) :
    ¬ ∃ f, G.Packing f := by
  rintro ⟨f,p⟩
  obtain ⟨g,pg,closed,_⟩ := extend p.1 N M
  exact ((exception_iff conn).mpr ex).obstruction ⟨g,extension_distant p pg closed⟩

theorem unpad_solution (N : Catalog V) (M : Catalog E)
    (h : G.pad.Solved (M.sum (tips N))) :
    ∃ f, G.Packing f ∧ G.FullEnds f ∧ G.Optimal M f := by
  let W := M.sum (tips N)
  obtain ⟨u,mf⟩ := G.pad.minimum W
  obtain ⟨g,pg,cg⟩ := h u mf.1
  refine ⟨trim g,trim_dist pg.distant,trim_ends pg,?_⟩
  intro f pf
  obtain ⟨z,pz,_,eq⟩ := extend pf N M
  exact Nat.le_trans (trim_cost g M N) (Nat.le_trans cg
    (Nat.le_trans (mf.2 z pz.1) (Nat.le_of_eq eq)))

#print axioms obstruction
#print axioms unpad_solution
end Network.Subcubic
end

/- 106. Network/Line.lean -/
section
/-! Check the line-graph convention directly. -/
namespace Network.Subcubic
variable {V E : Type} (G : Subcubic V E)

def Meet (e d : E) := ∃ x, e ∈ G.row x ∧ d ∈ G.row x

/-- Walks of exactly k steps in the simple line graph. -/
inductive Walk : Nat → E → E → Prop where
  | zero (e : E) : Walk 0 e e
  | step {n : Nat} {e d s : E} : Walk n e d → d ≠ s → G.Meet d s → Walk (n+1) e s

def Within (n : Nat) (e d : E) := ∃ k, k ≤ n ∧ G.Walk k e d

def LinePacking (f : Paint E) := G.Proper f ∧
  ∀ ⦃e d⦄, f e = none → f d = none → e ≠ d → ∀ k, G.Walk k e d → 4 ≤ k

variable {G} {x y z : V} {e d s : E} {n : Nat} {f : Paint E}

theorem Within.add (h : G.Within n e d) (m : G.Meet d s) : G.Within (n+1) e s := by
  obtain ⟨k,le,p⟩ := h
  by_cases eq : d = s
  · exact ⟨k,by omega,eq ▸ p⟩
  · exact ⟨_,Nat.succ_le_succ le,.step p eq m⟩

theorem nearby (i : e ∈ G.row x) (j : d ∈ G.row y) (h : G.Close x y) : G.Within 3 e d := by
  have start : G.Within 0 e e := ⟨0,Nat.le_refl _,.zero e⟩
  rcases h with rfl|⟨r,u,v,_⟩|⟨z,⟨r,a,b,_⟩,⟨t,c,w,_⟩⟩
  · exact ((start.add ⟨x,i,i⟩).add ⟨x,i,i⟩).add ⟨x,i,j⟩
  · exact ((start.add ⟨x,i,i⟩).add (d := e) (s := r) ⟨x,i,u⟩).add ⟨y,v,j⟩
  · exact ((start.add (s := r) ⟨x,i,a⟩).add (s := t) ⟨z,b,c⟩).add ⟨y,w,j⟩

theorem same_edge (a : e ∈ G.row x) (b : e ∈ G.row y) : x = y ∨ G.Adj x y :=
  (Classical.em (x = y)).imp_right fun ne => ⟨_,a,b,ne⟩

theorem two_steps (a : x = z ∨ G.Adj x z) (b : z = y ∨ G.Adj z y) : G.Close x y := by
  rcases a with rfl|a
  · exact b.imp_right Or.inl
  rcases b with rfl|b
  · exact .inr (.inl a)
  · exact .inr (.inr ⟨_,a,b⟩)

theorem short_walk (ne : e ≠ d) (h : G.Walk n e d) (le : n ≤ 3) :
    ∃ x y, e ∈ G.row x ∧ d ∈ G.row y ∧ G.Close x y := by
  cases h with
  | zero => contradiction
  | step h _ m =>
    obtain ⟨y,iy,j⟩ := m
    cases h with
    | zero => exact ⟨y,y,iy,j,.inl rfl⟩
    | step h _ m =>
      obtain ⟨z,iz,zs⟩ := m
      cases h with
      | zero => exact ⟨z,y,iz,j,(same_edge zs iy).imp_right Or.inl⟩
      | step h _ m =>
        obtain ⟨x,ix,xr⟩ := m
        cases h with
        | zero => exact ⟨x,y,ix,j,two_steps (same_edge xr iz) (same_edge zs iy)⟩
        | step => omega

theorem line_iff : G.LinePacking f ↔ G.Packing f := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    intro e d he hd ne x y i j close
    obtain ⟨k,le,w⟩ := nearby i j close
    have := h he hd ne k w
    omega
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    intro e d he hd ne k w
    by_cases b : 4 ≤ k
    · exact b
    obtain ⟨x,y,i,j,close⟩ := short_walk ne w (by omega)
    exact False.elim (h he hd ne i j close)

#print axioms line_iff
end Network.Subcubic
end

/- 107. Network/Conclusion.lean -/
section
/-! General conclusion with the finite calculation as a parameter.
Network.lean supplies its closed kernel proof. -/
namespace Network.Subcubic
variable {V E : Type} {G : Subcubic V E}

theorem from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional) :
    ∃ f, G.LinePacking f ∧ G.FullEnds f ∧ G.Optimal M f := by
  have padGood : ¬G.pad.Exceptional := fun ex => ok ((exception_iff conn).mp ex)
  have solved := Net.by_table test (N.sum (tips N)) (M.sum (tips N)) (connected conn) padGood
  obtain ⟨f,p,q,h⟩ := unpad_solution N M solved
  exact ⟨f,line_iff.mpr p,q,h⟩

theorem exceptions (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ex : G.Exceptional) : ¬ ∃ f, G.LinePacking f :=
  fun ⟨f,p⟩ => obstruction N M conn ex ⟨f,line_iff.mp p⟩

#print axioms from_table
#print axioms exceptions
end Network.Subcubic
end

/- 108. Network/Reserved.lean -/
section
/-!
Colors reserved at vertices of degree below three. The length and
nodup conditions express precisely a set of 3-degree(x) colors.
The starting coloring must be minimum without the reservations.
-/
namespace Network.Subcubic
variable {V E : Type} (G : Subcubic V E) (r : V → List Hue)

def Avoids (f : Paint E) :=
  ∀ ⦃x e a⦄, e ∈ G.row x → a ∈ r x → f e ≠ some a

def Reserves := (∀ x, (r x).length = 3-(G.row x).length) ∧ ∀ x, (r x).Nodup

def colorTip (t : Tip V) : Hue :=
  if h : t.2.val < (r t.1).length then (r t.1)[t.2.val] else .X

def supply (f : Paint E) : Paint (Label V E) :=
  Sum.elim f (fun t => some (colorTip r t))

variable {G r} {f : Paint E} {x : V} {i j : Fin 3}

theorem Reserves.index (s : G.Reserves r) :
    i ∈ G.spare x ↔ i.val < (r x).length := by
  have test : ∀ n : Fin 4, ∀ z : Fin 3,
      z ∈ (Catalog.fin 3).all.take n.val ↔ z.val < n.val := by decide
  rw [s.1 x]
  exact test ⟨3-(G.row x).length,by omega⟩ i

theorem Reserves.color (s : G.Reserves r) (h : i ∈ G.spare x) :
    colorTip r (x,i) = (r x)[i.val]'(s.index.mp h) := dif_pos (s.index.mp h)

theorem Reserves.inject (s : G.Reserves r) (a : i ∈ G.spare x) (b : j ∈ G.spare x)
    (eq : colorTip r (x,i) = colorTip r (x,j)) : i = j := by
  rw [s.color a,s.color b] at eq
  have nd : List.Pairwise (· ≠ ·) (r x) := s.2 x
  have ha := s.index.mp a
  have hb := s.index.mp b
  have left : ¬ i.val < j.val := fun lt => List.pairwise_iff_getElem.mp nd _ _ ha hb lt eq
  have right : ¬ j.val < i.val := fun lt => List.pairwise_iff_getElem.mp nd _ _ hb ha lt eq.symm
  exact Fin.ext (by omega)

theorem Reserves.miss (s : G.Reserves r) (av : G.Avoids r f) {e : E}
    (a : i ∈ G.spare x) (he : e ∈ G.row x) : f e ≠ some (colorTip r (x,i)) := by
  rw [s.color a]
  exact av he (List.get_mem _ ⟨_,s.index.mp a⟩)

theorem Reserves.extends (s : G.Reserves r) (p : G.Proper f) (av : G.Avoids r f) :
    G.pad.Proper (supply r f) := by
  intro u e d c a b he hd
  cases u with
  | inr t => exact new_leaf a b
  | inl v =>
    cases e with
    | inl e =>
      cases d with
      | inl d => exact congrArg Sum.inl (p (original.mp a) (original.mp b) he hd)
      | inr t =>
        obtain ⟨x,i⟩ := t
        obtain ⟨rfl,h⟩ : v = x ∧ i ∈ G.spare v := port.mp b
        exact False.elim (s.miss av h (original.mp a) (he.trans hd.symm))
    | inr t =>
      obtain ⟨x,i⟩ := t
      obtain ⟨rfl,h⟩ : v = x ∧ i ∈ G.spare v := port.mp a
      cases d with
      | inl d => exact False.elim (s.miss av h (original.mp b) (hd.trans he.symm))
      | inr t =>
        obtain ⟨y,j⟩ := t
        obtain ⟨eq,k⟩ := port.mp b
        dsimp at eq k
        subst y
        have same := s.inject h k (Option.some.inj (he.trans hd.symm))
        rw [same]

theorem Reserves.trim_avoids (s : G.Reserves r) {g : Paint (Label V E)}
    (pg : G.pad.Proper g) (pin : G.pad.Pinned (supply r f) g) : G.Avoids r (trim g) := by
  intro x e a i m he
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp m
  have n : (r x).length ≤ 3 := by rw [s.1]; omega
  let t : Tip V := (x,⟨j.val,Nat.lt_of_lt_of_le j.isLt n⟩)
  have ht : t.2 ∈ G.spare t.1 := s.index.mpr j.isLt
  have ha : colorTip r t = a := (s.color ht).trans hj
  have col : g (.inr t) = some a :=
    (pin (attached ht).right (G.tip_leaf t)).trans (congrArg some ha)
  have eq := @pg (.inl x) (.inl e) (.inr t) a (original.mpr i) (attached ht).left he col
  contradiction

theorem prescribed_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional) (s : G.Reserves r)
    (p : G.Proper f) (minimum : G.Optimal M f) (av : G.Avoids r f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧ G.Avoids r g := by
  let W := M.sum (tips N)
  have same : W.cost (supply r f) = M.cost f := by
    have filled : ∀ t, supply r f (.inr t) ≠ none := fun t => Option.some_ne_none (colorTip r t)
    unfold W
    rw [Catalog.cost_sum,(tips N).no_blanks _ filled,Nat.add_zero]
    rfl
  have opt : G.pad.Minimum W (supply r f) := by
    refine ⟨s.extends p av,?_⟩
    intro h ph
    rw [same]
    exact Nat.le_trans (minimum _ (proper_trim ph)) (trim_cost _ M N)
  have safe : ¬G.pad.Exceptional := fun ex => ok ((exception_iff conn).mp ex)
  obtain ⟨g,pg,cost,pin⟩ :=
    Net.prescribed_by_table test (N.sum (tips N)) W (connected conn) safe _ opt
  refine ⟨trim g,line_iff.mpr (trim_dist pg.distant),trim_ends pg,?_,s.trim_avoids pg.1 pin⟩
  intro h ph
  rw [same] at cost
  exact Nat.le_trans (trim_cost g M N) (Nat.le_trans cost (minimum h ph))

#print axioms prescribed_from_table
end Network.Subcubic
end

/- 109. Network/Rooted.lean -/
section
/-! Translate the strengthened result for one prescribed deficient vertex.
A pendant edge in the padded graph witnesses the missing degree. -/
namespace Network.Subcubic
variable {V E : Type} {G : Subcubic V E} {x : V}

def Avoid (G : Subcubic V E) (x : V) (f : Paint E) :=
  ∀ ⦃e y⦄, f e = none → e ∈ G.row y → y ≠ x ∧ ¬G.Adj y x

theorem root_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (small : (G.row x).length ≤ 2) :
    ∃ f, G.LinePacking f ∧ G.FullEnds f ∧ G.Optimal M f ∧ G.Avoid x f := by
  have mark : G.pad.Marked (.inl x) :=
    Classical.byContradiction (fun no => by have := full no; omega)
  obtain ⟨z,⟨e,j⟩,leaf⟩ := mark
  have pe : G.pad.Pendant (.inl x) e := ⟨_,j,leaf⟩
  obtain ⟨g,pg,mg,ag⟩ := Net.root_by_table test (N.sum (tips N)) (M.sum (tips N))
    (connected conn) pe
  refine ⟨trim g,line_iff.mpr (trim_dist pg.distant),trim_ends pg,?_,?_⟩
  · intro u pu
    obtain ⟨w,pw,_,eq⟩ := extend pu N M
    exact Nat.le_trans (trim_cost g M N) (Nat.le_trans (mg.2 _ pw.1) (Nat.le_of_eq eq))
  intro d y hd iy
  have a := ag (d := .inl d) hd (.inl y) (original.mpr iy)
  exact ⟨fun eq => a.1 (congrArg Sum.inl eq),fun adj => a.2 (old_adj.mpr adj)⟩

theorem root_colors_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (small : (G.row x).length ≤ 2)
    {r : V → List Hue} (s : G.Reserves r) {f : Paint E}
    (p : G.Proper f) (minimum : G.Optimal M f) (av : G.Avoids r f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧ G.Avoids r g ∧ G.Avoid x g := by
  let W := M.sum (tips N)
  have same : W.cost (supply r f) = M.cost f := by
    have filled : ∀ t, supply r f (.inr t) ≠ none := fun t => Option.some_ne_none (colorTip r t)
    unfold W
    rw [Catalog.cost_sum,(tips N).no_blanks _ filled,Nat.add_zero]
    rfl
  have opt : G.pad.Minimum W (supply r f) := by
    refine ⟨s.extends p av,?_⟩
    intro h ph
    rw [same]
    exact Nat.le_trans (minimum _ (proper_trim ph)) (trim_cost _ M N)
  have mark : G.pad.Marked (.inl x) :=
    Classical.byContradiction (fun no => by have := full no; omega)
  obtain ⟨z,⟨e,j⟩,leaf⟩ := mark
  have pe : G.pad.Pendant (.inl x) e := ⟨_,j,leaf⟩
  obtain ⟨g,pg,mg,pin,ag⟩ := Net.root_prescribed test (N.sum (tips N)) W
    (connected conn) pe _ opt
  refine ⟨trim g,line_iff.mpr (trim_dist pg.distant),trim_ends pg,?_,s.trim_avoids pg.1 pin,?_⟩
  · intro h ph
    exact Nat.le_trans (trim_cost g M N)
      (Nat.le_trans (mg.2 _ opt.1) (Nat.le_trans (Nat.le_of_eq same) (minimum h ph)))
  intro d y hd iy
  have a := ag (d := .inl d) hd (.inl y) (original.mpr iy)
  exact ⟨fun eq => a.1 (congrArg Sum.inl eq),fun adj => a.2 (old_adj.mpr adj)⟩

#print axioms root_colors_from_table
#print axioms root_from_table
end Network.Subcubic
end

/- 110. Network/Fixed.lean -/
section
/-!
Keep the ordinary colors on a set S whose deletion does not lower
the unrestricted resistance. ProperAway ignores S in the color test.
It places no restrictions on the labels on S, so the minimum cost
over these colorings is exactly the resistance after deleting S.
-/
namespace Network.Subcubic
variable {V E : Type} (G : Subcubic V E) (S : E → Prop) (M : Catalog E)

def ProperAway (f : Paint E) := ∀ ⦃x e d a⦄, e ∈ G.row x → d ∈ G.row x → ¬S e → ¬S d →
    f e = some a → f d = some a → e = d

def OffOptimal (f : Paint E) := ∀ g, G.ProperAway S g → M.cost f ≤ M.cost g

def Protected (f : Paint E) := ∀ ⦃x d e⦄, d ∈ G.row x → e ∈ G.row x → S d → f e ≠ none

def splitSet (S : E → Prop) : Label V E → Prop := Sum.elim S (fun _ => False)

variable {G S M} {f : Paint E}

theorem OffOptimal.optimal (opt : G.OffOptimal S M f) : G.Optimal M f :=
  fun g pg => opt g (fun _ _ _ _ i j _ _ he hd => pg i j he hd)

theorem OffOptimal.pad (N : Catalog V) (opt : G.OffOptimal S M f) {u : Paint (Label V E)}
    (c : (M.sum (tips N)).cost u = M.cost f) :
    G.pad.OffOptimal (splitSet S) (M.sum (tips N)) u := by
  intro g pg
  have q : G.ProperAway S (trim g) := by
    intro x e d a i j ne nd he hd
    exact Sum.inl.inj (@pg (.inl x) (.inl e) (.inl d) a (original.mpr i)
      (original.mpr j) ne nd he hd)
  rw [c]
  exact Nat.le_trans (opt _ q) (trim_cost g M N)

theorem fixed_or_nonempty (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : (¬∃ e, S e) → ¬G.Exceptional)
    (p : G.Proper f) (opt : G.OffOptimal S M f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧
      (∀ e, S e → g e = f e) ∧ G.Protected S g := by
  by_cases a : ∃ e, S e
  · obtain ⟨e,se⟩ := a
    obtain ⟨x,_,_,ix,_⟩ := G.ends e
    have active : ∃ y d, G.pad.I y d ∧ splitSet S d :=
      ⟨.inl x,.inl e,original.mpr ix,se⟩
    obtain ⟨u,⟨pu,h⟩,_,cu⟩ := extend p N M
    obtain ⟨v,pv,cv,agrees,clear⟩ :=
      Net.Split.fixed test (N.sum (tips N)) (connected conn) active pu (opt.pad N cu)
    refine ⟨trim v,line_iff.mpr (trim_dist pv.distant),trim_ends pv,?_,?_,?_⟩
    · intro g pg
      rw [cu] at cv
      exact Nat.le_trans (trim_cost v M N) (Nat.le_trans cv (opt.optimal g pg))
    · intro d sd
      exact (agrees (.inl d) sd).trans (congrFun h d)
    · intro y d s i j sd
      exact @clear (.inl y) (.inl d) (.inl s) (original.mpr i) (original.mpr j) sd
  · obtain ⟨g,pg,eg,og⟩ := from_table test N M conn (ok a)
    exact ⟨g,pg,eg,og,fun e se => False.elim (a ⟨e,se⟩),
      fun _ d _ _ _ sd => False.elim (a ⟨d,sd⟩)⟩

theorem fixed_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (ok : ¬G.Exceptional)
    (p : G.Proper f) (opt : G.OffOptimal S M f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧
      (∀ e, S e → g e = f e) ∧ G.Protected S g :=
  fixed_or_nonempty test N M conn (fun _ => ok) p opt

#print axioms fixed_from_table
end Network.Subcubic
end

/- 111. Network/Bridges.lean -/
section
/-!
A bridge can be given an ordinary color at no cost, even when
some other edges are still absent. Iterate this observation and
apply the fixed-edge theorem to all bridges simultaneously.
-/
namespace Network.Subcubic
variable {V E : Type} (G : Subcubic V E)

/-- A cut consisting of just this edge. -/
def Bridge (e : E) := ∃ P : V → Prop,
    (∃ x y, e ∈ G.row x ∧ e ∈ G.row y ∧ P x ∧ ¬P y) ∧
    ∀ ⦃x y d⦄, d ∈ G.row x → d ∈ G.row y → P x → ¬P y → d = e

namespace Bridge
variable {G} {x y : V} {e d : E}

theorem free (f : Paint E) (ix : e ∈ G.row x) :
    ∃ a, ∀ d, d ∈ G.row x → d ≠ e → f d ≠ some a := by
  let h : Paint (Label V E) := Sum.elim f (fun _ => none)
  obtain ⟨a,avail⟩ := Net.missing_at_hole (G := G.pad) (x := .inl x) (e := .inl e)
    (f := Net.put h (.inl e) none) (original.mpr ix)
    (Net.put_at h (.inl e) none)
  refine ⟨a,?_⟩
  intro d i ne hd
  exact avail (.inl d) (original.mpr i)
    ((Net.put_off (E := Label V E) (e := .inl e) (d := .inl d) (fun eq => ne (Sum.inl.inj eq)) h none).trans hd)

def Left (G : Subcubic V E) (P : V → Prop) (e : E) := ∃ x, e ∈ G.row x ∧ P x

open Classical in
noncomputable def join (G : Subcubic V E) (P : V → Prop) (e : E)
    (a b : Hue) (f : Paint E) (d : E) :=
  if d = e then some a else if Left G P d then f d else (f d).map (Hue.swap a b)

/-- Reinsert a single bridge. The coloring on one side undergoes one
color transposition. No fresh blank can appear. -/
theorem insert (bridge : G.Bridge e) (S : E → Prop) (f : Paint E)
    (p : G.ProperAway (fun d => d = e ∨ S d) f) :
    ∃ g, G.ProperAway S g ∧ ∀ d, g d = none → f d = none := by
  classical
  obtain ⟨P,⟨x,y,ix,iy,hx,hy⟩,only⟩ := bridge
  obtain ⟨a,fa⟩ := free f ix
  obtain ⟨b,fb⟩ := free f iy
  let g := join G P e a b f
  have onE : g e = some a := if_pos rfl
  have left : ∀ ⦃z d⦄, d ∈ G.row z → d ≠ e → P z → g d = f d := by
    intro z d i ne pos
    exact (if_neg ne).trans (if_pos (show Left G P d from ⟨z,i,pos⟩))
  have right : ∀ ⦃z d⦄, d ∈ G.row z → d ≠ e → ¬P z →
      g d = (f d).map (Hue.swap a b) := by
    intro z d i ne neg
    have n : ¬Left G P d := fun ⟨v,j,m⟩ => ne (only j i m neg)
    exact (if_neg ne).trans (if_neg n)
  have both : ∀ z, e ∈ G.row z → z = x ∨ z = y := by
    obtain ⟨u,v,_,_,_,all⟩ := G.ends e
    have diff : x ≠ y := fun h => hy (h ▸ hx)
    intro z i
    have hu := all x ix
    have hv := all y iy
    have hz := all z i
    grind
  have avoid : ∀ ⦃z d⦄, e ∈ G.row z → d ∈ G.row z → d ≠ e → g d ≠ some a := by
    intro z d iz j ne
    rcases both z iz with rfl|rfl
    · rw [left j ne hx]
      exact fa _ j ne
    · rw [right j ne hy]
      intro k
      obtain ⟨c,hc,h⟩ := Option.map_eq_some_iff.mp k
      exact fb d j ne (hc.trans (congrArg some ((Hue.swap_inj a b)
        (h.trans (Hue.swap_right a b).symm))))
  refine ⟨g,?_,?_⟩
  · intro z d t c i j nd nt hd ht
    by_cases he : d = e
    · subst d
      by_cases eq : t = e
      · exact eq.symm
      exact False.elim (avoid i j eq (ht.trans (hd.symm.trans onE)))
    by_cases te : t = e
    · subst t
      exact False.elim (avoid j i he (hd.trans (ht.symm.trans onE)))
    have dd := not_or.mpr ⟨he,nd⟩
    have tt := not_or.mpr ⟨te,nt⟩
    by_cases y : P z
    · rw [left i he y] at hd
      rw [left j te y] at ht
      exact p i j dd tt hd ht
    rw [right i he y] at hd
    rw [right j te y] at ht
    obtain ⟨u,hu,cu⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨v,hv,cv⟩ := Option.map_eq_some_iff.mp ht
    have eq := Hue.swap_inj a b (cu.trans cv.symm)
    exact p i j dd tt hu (hv.trans (congrArg some eq.symm))
  · intro d k
    by_cases ne : d = e
    · subst d
      exact False.elim (Option.some_ne_none _ (onE.symm.trans k))
    obtain ⟨z,_,_,i,_⟩ := G.ends d
    by_cases pos : P z
    · exact (left i ne pos).symm.trans k
    rw [right i ne pos] at k
    exact Option.map_eq_none_iff.mp k

theorem restore_list (M : Catalog E) (L : List E) (cut : ∀ d ∈ L, G.Bridge d)
    (f : Paint E) (p : G.ProperAway (fun d => d ∈ L) f) :
    ∃ g, G.Proper g ∧ M.cost g ≤ M.cost f ∧ ∀ d, g d = none → f d = none := by
  induction L generalizing f with
  | nil => exact ⟨f,fun _ _ _ _ i j => p i j (by simp) (by simp),Nat.le_refl _,fun _ => id⟩
  | cons e L ih =>
    simp only [List.mem_cons] at p
    obtain ⟨g,pg,sub⟩ := insert (cut e (by simp)) (fun d => d ∈ L) f p
    have ss : M.blanks g ⊆ M.blanks f := fun _ h => M.blank.mpr (sub _ (M.blank.mp h))
    obtain ⟨h,ph,ch,old⟩ := ih (fun d m => cut _ (List.mem_cons_of_mem _ m)) g pg
    exact ⟨h,ph,Nat.le_trans ch (Lists.size (M.nodup_blanks g) ss).1,fun d m => sub _ (old d m)⟩

/-- Removing any subset of the bridges leaves the optimum unchanged. -/
theorem restore (M : Catalog E) {S : E → Prop} (cut : ∀ d, S d → G.Bridge d)
    (f : Paint E) (p : G.ProperAway S f) : ∃ g, G.Proper g ∧ M.cost g ≤ M.cost f ∧ ∀ d, g d = none → f d = none := by
  classical
  let L := M.all.filter fun d => decide (S d)
  have test : ∀ d, d ∈ L ↔ S d := by simp [L,M.mem]
  exact restore_list M L (fun d h => cut _ ((test d).mp h)) f
    (fun _ _ _ _ i j nd nt => p i j (mt (test _).mpr nd) (mt (test _).mpr nt))

theorem optimal {M : Catalog E} {S : E → Prop} (cut : ∀ d, S d → G.Bridge d)
    {f : Paint E} (opt : G.Optimal M f) : G.OffOptimal S M f := by
  intro g q
  obtain ⟨h,ph,ch,_⟩ := restore M cut g q
  exact Nat.le_trans (opt h ph) ch

end Bridge

#print axioms Bridge.restore
end Network.Subcubic
end

/- 112. Network/Assigned.lean -/
section
/-! Cut any nonempty edge set whose deletion preserves resistance. In each resulting component
one may name a deficient vertex. All named vertices get the extra step
in a single optimum packing with the cut colors fixed. -/
namespace Network.Subcubic
variable {V E : Type} {G : Subcubic V E} {S : E → Prop} {U P : V → Prop}
  {M : Catalog E} {f : Paint E}

def PartOff (G : Subcubic V E) (S : E → Prop) (P : V → Prop) :=
  ∀ ⦃x y d⦄, d ∈ G.row x → d ∈ G.row y → ¬S d → P x → P y

def Assigned (G : Subcubic V E) (S : E → Prop) (U : V → Prop) :=
  ∀ x, U x → ((G.row x).length ≤ 2 ∨ ∃ e, e ∈ G.row x ∧ S e) ∧
    ∀ y, U y → x ≠ y → ∃ P : V → Prop, G.PartOff S P ∧ P x ∧ ¬P y

def liftTargets (U : V → Prop) : Vert V → Prop := Sum.elim U (fun _ => False)

theorem PartOff.pad (a : G.PartOff S P) :
    G.pad.PartOff (splitSet S) (fun x => P (unpad x)) := by
  intro x y d i j off
  cases d with
  | inl e =>
    obtain ⟨u,rfl,h⟩ := on_old i
    obtain ⟨v,rfl,k⟩ := on_old j
    exact a h k off
  | inr t =>
    rcases (on_new i).2 with rfl|rfl <;> rcases (on_new j).2 with rfl|rfl <;> exact id

theorem Assigned.pad (a : G.Assigned S U) :
    G.pad.Designated (splitSet S) (liftTargets U) := by
  intro v uv
  cases v with
  | inr t => exact False.elim uv
  | inl x =>
    obtain ⟨atx,apart⟩ := a x uv
    constructor
    · rcases atx with h|⟨e,i,s⟩
      · left
        exact Classical.byContradiction fun no => by have := full no; omega
      exact .inr ⟨.inl e,original.mpr i,s⟩
    intro w uw ne
    cases w with
    | inr t => exact False.elim uw
    | inl y =>
      obtain ⟨P,p,px,py⟩ := apart _ uw (fun eq => ne (congrArg Sum.inl eq))
      exact ⟨_,p.pad,px,py⟩

theorem minimum (G : Subcubic V E) (M : Catalog E) : ∃ f, G.Proper f ∧ G.Optimal M f := by
  have empty : G.Proper (fun _ => none) := by
    intro x e d a _ _ h; contradiction
  obtain ⟨⟨f,p⟩,m⟩ := minimize (fun g : {h // G.Proper h} => M.cost g.val) ⟨_,empty⟩
  exact ⟨f,p,fun g pg => m ⟨g,pg⟩⟩

theorem fixed_with_roots_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (any : ∃ d, S d) (sel : G.Assigned S U)
    (p : G.Proper f) (opt : G.OffOptimal S M f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧
      (∀ e, S e → g e = f e) ∧ G.Protected S g ∧ ∀ x, U x → G.Avoid x g := by
  obtain ⟨e,se⟩ := any
  obtain ⟨x,_,_,ix,_⟩ := G.ends e
  have active : ∃ y d, G.pad.I y d ∧ splitSet S d :=
    ⟨.inl x,.inl e,original.mpr ix,se⟩
  obtain ⟨u,⟨pu,h⟩,_,cu⟩ := extend p N M
  obtain ⟨v,pv,cv,agrees,clear,avoid⟩ :=
    Net.Split.strong test (N.sum (tips N)) sel.pad (connected conn) active pu (opt.pad N cu)
  refine ⟨trim v,line_iff.mpr (trim_dist pv.distant),trim_ends pv,?_,?_,?_,?_⟩
  · intro g pg
    rw [cu] at cv
    exact Nat.le_trans (trim_cost v M N) (Nat.le_trans cv (opt.optimal g pg))
  · intro d sd
    exact (agrees (.inl d) sd).trans (congrFun h d)
  · intro y d s i j sd
    exact @clear (.inl y) (.inl d) (.inl s) (original.mpr i) (original.mpr j) sd
  intro y uy d z hd j
  have t := avoid (.inl y) uy (d := .inl d) hd (.inl z) (original.mpr j)
  exact ⟨fun eq => t.1 (congrArg Sum.inl eq),fun adj => t.2 (old_adj.mpr adj)⟩

theorem assigned_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (cut : ∀ d, S d → G.Bridge d) (any : ∃ d, S d)
    (sel : G.Assigned S U) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧ G.Protected S g ∧
      ∀ x, U x → G.Avoid x g := by
  obtain ⟨f,pf,opt⟩ := G.minimum M
  obtain ⟨g,p,m,o,_,q,s⟩ := fixed_with_roots_from_table test N M conn any sel pf
    (Bridge.optimal cut opt)
  exact ⟨g,p,m,o,q,s⟩

#print axioms fixed_with_roots_from_table
#print axioms assigned_from_table
end Network.Subcubic
end

/- 113. Network/Orient.lean -/
section
/-! Orient every bridge away from a chosen vertex. Two distinct far
endpoints lie in distinct components after deleting the bridges. This
argument needs only cut closure and avoids constructing a quotient tree. -/
namespace Network.Subcubic
variable {V E : Type} {G : Subcubic V E} {P Q : V → Prop} {x y r : V} {d e : E}

structure Shore (G : Subcubic V E) (r : V) (d : E) (x : V) (P : V → Prop) : Prop where
  outside : ¬P r
  inside : P x
  edge : d ∈ G.row x
  bridge : G.Bridge d
  boundary : ∀ ⦃u v a⦄, a ∈ G.row u → a ∈ G.row v → P u → ¬P v → a = d ∧ u = x

def Chosen (G : Subcubic V E) (r x : V) := x = r ∨ ∃ d P, G.Shore r d x P

theorem incidence (i : d ∈ G.row x) (j : d ∈ G.row y) (ne : x ≠ y) :
    ∀ z, d ∈ G.row z → z = x ∨ z = y := by
  obtain ⟨u,v,_,_,_,all⟩ := G.ends d
  intro z k
  have := all x i
  have := all y j
  have := all z k
  grind

theorem shore_of (i : d ∈ G.row x) (j : d ∈ G.row y) (px : P x) (ny : ¬P y)
    (cut : ∀ ⦃u v a⦄, a ∈ G.row u → a ∈ G.row v → P u → ¬P v → a = d) (pr : ¬P r) :
    G.Shore r d x P := by
  refine ⟨pr,px,i,⟨P,⟨x,y,i,j,px,ny⟩,cut⟩,?_⟩
  intro u v a h k pu nv
  have eq := cut h k pu nv
  subst a
  exact ⟨rfl,(incidence i j (fun e => ny (e ▸ px)) u h).resolve_right (fun e => ny (e ▸ pu))⟩

theorem Bridge.orient (h : G.Bridge d) (r : V) : ∃ x P, G.Shore r d x P := by
  obtain ⟨P,⟨x,y,i,j,px,ny⟩,cut⟩ := h
  by_cases t : P r
  · refine ⟨y,fun z => ¬P z,shore_of j i ny (fun n => n px) ?_ (fun n => n t)⟩
    exact fun _ _ _ h k no yes => cut k h (Classical.byContradiction yes) no
  exact ⟨_,_,shore_of i j px ny cut t⟩

theorem PartOff.compl {S : E → Prop} (p : G.PartOff S P) : G.PartOff S (fun z => ¬P z) :=
  fun _ _ _ i j off nx y => nx (p j i off y)

theorem Shore.part (h : G.Shore r d x P) : G.PartOff G.Bridge P := by
  intro u v a i j ne pu
  apply Classical.byContradiction
  intro nv
  exact ne ((h.boundary i j pu nv).1.symm ▸ h.bridge)

theorem Shore.separate (conn : G.Connected) (h : G.Shore r d x P) (k : G.Shore r e y Q)
    (ne : x ≠ y) : ¬P y ∨ ¬Q x := by
  by_cases inP : P y
  · right
    intro qx
    have closed : ∀ ⦃u v⦄, G.Adj u v → P u ∨ Q u → P v ∨ Q v := by
      rintro u v ⟨a,i,j,_⟩ m
      apply Classical.byContradiction
      intro no
      have np := fun p => no (.inl p)
      have nq := fun q => no (.inr q)
      have both : P u ∧ Q u := by
        rcases m with p|q
        · exact ⟨p,(h.boundary i j p np).2.symm ▸ qx⟩
        exact ⟨(k.boundary i j q nq).2.symm ▸ inP,q⟩
      exact ne ((h.boundary i j both.1 np).2.symm.trans (k.boundary i j both.2 nq).2)
    exact (conn (fun z => P z ∨ Q z) ⟨_,.inl h.inside⟩ closed r).elim h.outside k.outside
  exact .inl inP

theorem chosen_assigned (conn : G.Connected)
    (atRoot : (G.row r).length ≤ 2 ∨ ∃ e, e ∈ G.row r ∧ G.Bridge e) :
    G.Assigned G.Bridge (G.Chosen r) := by
  intro x hx
  constructor
  · rcases hx with rfl | ⟨d,P,h⟩
    · exact atRoot
    exact .inr ⟨d,h.edge,h.bridge⟩
  intro y hy ne
  rcases hx with rfl|⟨d,P,h⟩ <;> rcases hy with rfl|⟨e,Q,k⟩
  · contradiction
  · exact ⟨_,k.part.compl,k.outside,fun a => a k.inside⟩
  · exact ⟨_,h.part,h.inside,h.outside⟩
  rcases h.separate conn k ne with ny|nx
  · exact ⟨_,h.part,h.inside,ny⟩
  exact ⟨_,k.part.compl,nx,fun a => a k.inside⟩

theorem specified_colors_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (bridge : G.Bridge d)
    {u : Paint E} (pu : G.Proper u) (opt : G.Optimal M u) :
    ∃ f, G.LinePacking f ∧ G.FullEnds f ∧ G.Optimal M f ∧
      (∀ e, G.Bridge e → f e = u e) ∧ G.Protected G.Bridge f ∧
      (∀ x, d ∈ G.row x → G.Avoid x f) ∧
      (∀ e, G.Bridge e → ∃ x, e ∈ G.row x ∧ G.Avoid x f) := by
  obtain ⟨r,_,_,ir,_⟩ := G.ends d
  have sel := chosen_assigned conn (r := r) (.inr ⟨_,ir,bridge⟩)
  obtain ⟨f,p,a,m,z,q,s⟩ := fixed_with_roots_from_table test N M conn ⟨_,bridge⟩ sel pu
    (Bridge.optimal (fun _ cut => cut) opt)
  refine ⟨f,p,a,m,z,q,?_,?_⟩
  · obtain ⟨x,P,h⟩ := bridge.orient r
    have ne : r ≠ x := fun eq => h.outside (eq.symm ▸ h.inside)
    intro y iy
    rcases incidence ir h.edge ne y iy with rfl|rfl
    · exact s _ (.inl rfl)
    exact s _ (.inr ⟨_,_,h⟩)
  intro e k
  obtain ⟨x,P,h⟩ := k.orient r
  exact ⟨_,h.edge,s _ (.inr ⟨_,_,h⟩)⟩

theorem specified_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (bridge : G.Bridge d) :
    ∃ f, G.LinePacking f ∧ G.FullEnds f ∧ G.Optimal M f ∧ G.Protected G.Bridge f ∧
      (∀ x, d ∈ G.row x → G.Avoid x f) ∧
      (∀ e, G.Bridge e → ∃ x, e ∈ G.row x ∧ G.Avoid x f) := by
  obtain ⟨f,pf,opt⟩ := G.minimum M
  obtain ⟨g,p,m,k,_,q,a,b⟩ := specified_colors_from_table test N M conn bridge pf opt
  exact ⟨g,p,m,k,q,a,b⟩

#print axioms specified_colors_from_table
#print axioms specified_from_table
end Network.Subcubic
end

/- 114. Network/Tests.lean -/
section
-- Generated by src/export_all.py. Each batch is reduced by the Lean kernel.
namespace Packing.Local
open Packing.Dense
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 16384

theorem part5_5_0_ok : checked 5 part5_5_0 = true := by decide +kernel
theorem part5_5_1_ok : checked 5 part5_5_1 = true := by decide +kernel
theorem valid5_5 : validated 5 5 = true := by
  rw [validated,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change checked 5 book5_5 = true
    simp only [book5_5,checked_append,part5_5_0_ok,part5_5_1_ok,Bool.true_and]

theorem part5_7_0_ok : checked 7 part5_7_0 = true := by decide +kernel
theorem part5_7_1_ok : checked 7 part5_7_1 = true := by decide +kernel
theorem part5_7_2_ok : checked 7 part5_7_2 = true := by decide +kernel
theorem part5_7_3_ok : checked 7 part5_7_3 = true := by decide +kernel
theorem part5_7_4_ok : checked 7 part5_7_4 = true := by decide +kernel
theorem part5_7_5_ok : checked 7 part5_7_5 = true := by decide +kernel
theorem part5_7_6_ok : checked 7 part5_7_6 = true := by decide +kernel
theorem part5_7_7_ok : checked 7 part5_7_7 = true := by decide +kernel
theorem valid5_7 : validated 5 7 = true := by
  rw [validated,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change checked 7 book5_7 = true
    simp only [book5_7,checked_append,part5_7_0_ok,part5_7_1_ok,part5_7_2_ok,part5_7_3_ok,part5_7_4_ok,part5_7_5_ok,part5_7_6_ok,part5_7_7_ok,Bool.true_and]

theorem part5_9_0_ok : checked 9 part5_9_0 = true := by decide +kernel
theorem part5_9_1_ok : checked 9 part5_9_1 = true := by decide +kernel
theorem part5_9_2_ok : checked 9 part5_9_2 = true := by decide +kernel
theorem part5_9_3_ok : checked 9 part5_9_3 = true := by decide +kernel
theorem part5_9_4_ok : checked 9 part5_9_4 = true := by decide +kernel
theorem part5_9_5_ok : checked 9 part5_9_5 = true := by decide +kernel
theorem part5_9_6_ok : checked 9 part5_9_6 = true := by decide +kernel
theorem part5_9_7_ok : checked 9 part5_9_7 = true := by decide +kernel
theorem part5_9_8_ok : checked 9 part5_9_8 = true := by decide +kernel
theorem part5_9_9_ok : checked 9 part5_9_9 = true := by decide +kernel
theorem valid5_9 : validated 5 9 = true := by
  rw [validated,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change checked 9 book5_9 = true
    simp only [book5_9,checked_append,part5_9_0_ok,part5_9_1_ok,part5_9_2_ok,part5_9_3_ok,part5_9_4_ok,part5_9_5_ok,part5_9_6_ok,part5_9_7_ok,part5_9_8_ok,part5_9_9_ok,Bool.true_and]

theorem valid5_11 : validated 5 11 = true := by decide +kernel

theorem part7_7_0_ok : checked 7 part7_7_0 = true := by decide +kernel
theorem part7_7_1_ok : checked 7 part7_7_1 = true := by decide +kernel
theorem part7_7_2_ok : checked 7 part7_7_2 = true := by decide +kernel
theorem part7_7_3_ok : checked 7 part7_7_3 = true := by decide +kernel
theorem part7_7_4_ok : checked 7 part7_7_4 = true := by decide +kernel
theorem part7_7_5_ok : checked 7 part7_7_5 = true := by decide +kernel
theorem part7_7_6_ok : checked 7 part7_7_6 = true := by decide +kernel
theorem part7_7_7_ok : checked 7 part7_7_7 = true := by decide +kernel
theorem part7_7_8_ok : checked 7 part7_7_8 = true := by decide +kernel
theorem part7_7_9_ok : checked 7 part7_7_9 = true := by decide +kernel
theorem part7_7_10_ok : checked 7 part7_7_10 = true := by decide +kernel
theorem part7_7_11_ok : checked 7 part7_7_11 = true := by decide +kernel
theorem part7_7_12_ok : checked 7 part7_7_12 = true := by decide +kernel
theorem part7_7_13_ok : checked 7 part7_7_13 = true := by decide +kernel
theorem part7_7_14_ok : checked 7 part7_7_14 = true := by decide +kernel
theorem part7_7_15_ok : checked 7 part7_7_15 = true := by decide +kernel
theorem part7_7_16_ok : checked 7 part7_7_16 = true := by decide +kernel
theorem part7_7_17_ok : checked 7 part7_7_17 = true := by decide +kernel
theorem part7_7_18_ok : checked 7 part7_7_18 = true := by decide +kernel
theorem part7_7_19_ok : checked 7 part7_7_19 = true := by decide +kernel
theorem part7_7_20_ok : checked 7 part7_7_20 = true := by decide +kernel
theorem part7_7_21_ok : checked 7 part7_7_21 = true := by decide +kernel
theorem part7_7_22_ok : checked 7 part7_7_22 = true := by decide +kernel
theorem part7_7_23_ok : checked 7 part7_7_23 = true := by decide +kernel
theorem part7_7_24_ok : checked 7 part7_7_24 = true := by decide +kernel
theorem part7_7_25_ok : checked 7 part7_7_25 = true := by decide +kernel
theorem part7_7_26_ok : checked 7 part7_7_26 = true := by decide +kernel
theorem part7_7_27_ok : checked 7 part7_7_27 = true := by decide +kernel
theorem part7_7_28_ok : checked 7 part7_7_28 = true := by decide +kernel
theorem part7_7_29_ok : checked 7 part7_7_29 = true := by decide +kernel
theorem part7_7_30_ok : checked 7 part7_7_30 = true := by decide +kernel
theorem part7_7_31_ok : checked 7 part7_7_31 = true := by decide +kernel
theorem part7_7_32_ok : checked 7 part7_7_32 = true := by decide +kernel
theorem part7_7_33_ok : checked 7 part7_7_33 = true := by decide +kernel
theorem part7_7_34_ok : checked 7 part7_7_34 = true := by decide +kernel
theorem part7_7_35_ok : checked 7 part7_7_35 = true := by decide +kernel
theorem valid7_7 : validated 7 7 = true := by
  rw [validated,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change checked 7 book7_7 = true
    simp only [book7_7,checked_append,part7_7_0_ok,part7_7_1_ok,part7_7_2_ok,part7_7_3_ok,part7_7_4_ok,part7_7_5_ok,part7_7_6_ok,part7_7_7_ok,part7_7_8_ok,part7_7_9_ok,part7_7_10_ok,part7_7_11_ok,part7_7_12_ok,part7_7_13_ok,part7_7_14_ok,part7_7_15_ok,part7_7_16_ok,part7_7_17_ok,part7_7_18_ok,part7_7_19_ok,part7_7_20_ok,part7_7_21_ok,part7_7_22_ok,part7_7_23_ok,part7_7_24_ok,part7_7_25_ok,part7_7_26_ok,part7_7_27_ok,part7_7_28_ok,part7_7_29_ok,part7_7_30_ok,part7_7_31_ok,part7_7_32_ok,part7_7_33_ok,part7_7_34_ok,part7_7_35_ok,Bool.true_and]

theorem part7_9_0_ok : checked 9 part7_9_0 = true := by decide +kernel
theorem part7_9_1_ok : checked 9 part7_9_1 = true := by decide +kernel
theorem part7_9_2_ok : checked 9 part7_9_2 = true := by decide +kernel
theorem part7_9_3_ok : checked 9 part7_9_3 = true := by decide +kernel
theorem part7_9_4_ok : checked 9 part7_9_4 = true := by decide +kernel
theorem part7_9_5_ok : checked 9 part7_9_5 = true := by decide +kernel
theorem part7_9_6_ok : checked 9 part7_9_6 = true := by decide +kernel
theorem valid7_9 : validated 7 9 = true := by
  rw [validated,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change checked 9 book7_9 = true
    simp only [book7_9,checked_append,part7_9_0_ok,part7_9_1_ok,part7_9_2_ok,part7_9_3_ok,part7_9_4_ok,part7_9_5_ok,part7_9_6_ok,Bool.true_and]

theorem valid7_11 : validated 7 11 = true := by decide +kernel

theorem part9_9_0_ok : checked 9 part9_9_0 = true := by decide +kernel
theorem part9_9_1_ok : checked 9 part9_9_1 = true := by decide +kernel
theorem part9_9_2_ok : checked 9 part9_9_2 = true := by decide +kernel
theorem part9_9_3_ok : checked 9 part9_9_3 = true := by decide +kernel
theorem part9_9_4_ok : checked 9 part9_9_4 = true := by decide +kernel
theorem part9_9_5_ok : checked 9 part9_9_5 = true := by decide +kernel
theorem part9_9_6_ok : checked 9 part9_9_6 = true := by decide +kernel
theorem part9_9_7_ok : checked 9 part9_9_7 = true := by decide +kernel
theorem part9_9_8_ok : checked 9 part9_9_8 = true := by decide +kernel
theorem part9_9_9_ok : checked 9 part9_9_9 = true := by decide +kernel
theorem part9_9_10_ok : checked 9 part9_9_10 = true := by decide +kernel
theorem part9_9_11_ok : checked 9 part9_9_11 = true := by decide +kernel
theorem part9_9_12_ok : checked 9 part9_9_12 = true := by decide +kernel
theorem part9_9_13_ok : checked 9 part9_9_13 = true := by decide +kernel
theorem valid9_9 : validated 9 9 = true := by
  rw [validated,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change checked 9 book9_9 = true
    simp only [book9_9,checked_append,part9_9_0_ok,part9_9_1_ok,part9_9_2_ok,part9_9_3_ok,part9_9_4_ok,part9_9_5_ok,part9_9_6_ok,part9_9_7_ok,part9_9_8_ok,part9_9_9_ok,part9_9_10_ok,part9_9_11_ok,part9_9_12_ok,part9_9_13_ok,Bool.true_and]

theorem valid9_11 : validated 9 11 = true := by decide +kernel

theorem part11_11_0_ok : checked 11 part11_11_0 = true := by decide +kernel
theorem valid11_11 : validated 11 11 = true := by
  rw [validated,Bool.and_eq_true]
  constructor
  · decide +kernel
  · change checked 11 book11_11 = true
    exact part11_11_0_ok

theorem tested : (sizes.all fun p => validated p.1 p.2) = true := by
  simp only [sizes,List.all_cons,List.all_nil,valid5_5,valid5_7,valid5_9,valid5_11,valid7_7,valid7_9,valid7_11,valid9_9,valid9_11,valid11_11,Bool.true_and]

#print axioms tested
end Packing.Local
end

/- 115. Network.lean -/
section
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
end
