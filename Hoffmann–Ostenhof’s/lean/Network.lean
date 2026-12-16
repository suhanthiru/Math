import Std

/-!
Loopless cubic multigraphs with named edges. A star is an ordered list of
three incidences. Distinct edges may have the same two endpoints.
All arguments in this file are independent of the size of the graph.
-/
namespace Removable

inductive Hue where | red | green | blue
deriving DecidableEq, Repr

def Hue.bits : Hue → Bool × Bool
  | .red => (true, false)
  | .green => (false, true)
  | .blue => (true, true)

def Hue.flip (d : Hue) (a : Hue) : Hue :=
  match d, a with
  | .red, .green => .blue
  | .red, .blue => .green
  | .green, .red => .blue
  | .green, .blue => .red
  | .blue, .red => .green
  | .blue, .green => .red
  | _, x => x

@[simp] theorem Hue.flip_self (d : Hue) : d.flip d = d := by cases d <;> rfl
@[simp] theorem Hue.flip_flip (d a : Hue) : d.flip (d.flip a) = a := by
  cases d <;> cases a <;> rfl
@[simp] theorem Hue.flip_eq (d a : Hue) : d.flip a = d ↔ a = d := by
  cases d <;> cases a <;> decide
theorem Hue.flip_ne (d a : Hue) (h : a ≠ d) : d.flip a ≠ a := by
  cases d <;> cases a <;> first | decide | contradiction
theorem Hue.flip_comp (d a b : Hue) (ha : a ≠ d) (hb : b ≠ d) :
    d.flip a = b ↔ a ≠ b := by
  cases d <;> cases a <;> cases b <;> first | decide | contradiction

def allDiff {α : Type} (a b c : α) := a ≠ b ∧ b ≠ c ∧ a ≠ c

def kadd (x y : Bool × Bool) : Bool × Bool := (x.1 ^^ y.1, x.2 ^^ y.2)
def kz := (false,false)
def zeroAt (x y z : Bool × Bool) := kadd (kadd x y) z = kz

theorem tait_xyz (a b c : Hue) : zeroAt a.bits b.bits c.bits ↔ allDiff a b c := by
  cases a <;> cases b <;> cases c <;> simp [zeroAt,kadd,kz,Hue.bits,allDiff]

structure Cubic (V E : Type) where
  l : E → V
  r : E → V
  a : V → E
  b : V → E
  c : V → E
  loopless : ∀ e, l e ≠ r e
  distinct : ∀ v, allDiff (a v) (b v) (c v)
  inc : ∀ v e, (e = a v ∨ e = b v ∨ e = c v) ↔ (v = l e ∨ v = r e)

namespace Cubic
variable {V E : Type} (G : Cubic V E)

def Tait (f : E → Hue) :=
  ∀ v, allDiff (f (G.a v)) (f (G.b v)) (f (G.c v))

def Flow (x : E → Bool × Bool) :=
  ∀ v, zeroAt (x (G.a v)) (x (G.b v)) (x (G.c v))

def White (e : E) :=
  ∃ x : E → Bool × Bool, G.Flow x ∧ ∀ j, x j = kz ↔ j = e

def At (v : V) (e : E) := v = G.l e ∨ v = G.r e

theorem Tait.flow {G : Cubic V E} {f : E → Hue} (t : G.Tait f) :
    G.Flow (fun j => (f j).bits) :=
  fun v => (tait_xyz _ _ _).mpr (t v)

theorem color_ne {f : E → Hue} (t : G.Tait f) {v : V} {i j : E}
    (iv : G.At v i) (jv : G.At v j) (ne : i ≠ j) : f i ≠ f j := by
  have hi := (G.inc v i).mpr iv
  have hj := (G.inc v j).mpr jv
  obtain ⟨h₁,h₂,h₃⟩ := t v
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | contradiction | exact h₁ | exact h₂ | exact h₃ |
      exact Ne.symm h₁ | exact Ne.symm h₂ | exact Ne.symm h₃

def bd (p : E → Bool) (v : V) : Bool :=
  p (G.a v) ^^ p (G.b v) ^^ p (G.c v)

noncomputable section
open Classical

def mark {X : Type} (x y : X) : Bool := decide (x = y)

@[simp] theorem mark_self {X : Type} (x : X) : mark x x = true := by simp [mark]
theorem mark_off {X : Type} {x y : X} (h : x ≠ y) : mark x y = false := by
  simp [mark,h]

theorem bd_single (e : E) (v : V) :
    G.bd (fun j => mark e j) v = (mark v (G.l e) ^^ mark v (G.r e)) := by
  obtain ⟨ab,bc,ac⟩ := G.distinct v
  have lr := G.loopless e
  have inc := G.inc v e
  have star : G.bd (fun j => mark e j) v =
      decide (e = G.a v ∨ e = G.b v ∨ e = G.c v) := by
    by_cases ha : e = G.a v
    · subst e; simp [bd,ab,ac,mark]
    by_cases hb : e = G.b v
    · subst e; simp [bd,ha,bc,mark]
    simp [bd,ha,hb,mark]
  rw [star]
  by_cases hl : v = G.l e
  · rw [decide_eq_true (inc.mpr (Or.inl hl))]
    simp [mark,hl,lr]
  · have hi : (e = G.a v ∨ e = G.b v ∨ e = G.c v) ↔ v = G.r e :=
      inc.trans (or_iff_right hl)
    simp [mark,hi,hl]

theorem bd_xor (p q : E → Bool) (v : V) :
    G.bd (fun i => p i ^^ q i) v = (G.bd p v ^^ G.bd q v) := by
  have rule : ∀ a b c d e f : Bool, (a ^^ b ^^ (c ^^ d) ^^ (e ^^ f)) =
      ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f)) := by decide
  exact rule _ _ _ _ _ _

/-- An odd-boundary witness using edges of the two colors other than d.
It has the same connectivity effect as a path, and allows a short proof
without any choice of an ordering along a path. -/
def Access (f : E → Hue) (d : Hue) (u v : V) :=
  ∃ p : E → Bool, (∀ j, f j = d → p j = false) ∧
    ∀ w, G.bd p w = (mark w u ^^ mark w v)

theorem access_self (f : E → Hue) (d : Hue) (u : V) : G.Access f d u u := by
  exact ⟨fun _ => false, fun _ _ => rfl, fun w => by simp [bd]⟩

theorem access_ext {f g : E → Hue} {d : Hue} (eq : ∀ j, f j = d ↔ g j = d)
    (u v : V) : G.Access f d u v ↔ G.Access g d u v := by
  simp only [Access,eq]

theorem access_ends {f : E → Hue} {d : Hue} (u : V) {j : E} (h : f j ≠ d) :
    G.Access f d u (G.l j) ↔ G.Access f d u (G.r j) := by
  constructor <;> rintro ⟨p,hp,bp⟩ <;>
    refine ⟨fun i => p i ^^ mark j i, ?_, ?_⟩
  · intro i hi
    have ne : j ≠ i := fun e => h (e ▸ hi)
    simp [hp i hi,mark_off ne]
  · intro w
    rw [G.bd_xor p (fun i => mark j i), bp, G.bd_single]
    simp [Bool.xor_assoc]
  · intro i hi
    have ne : j ≠ i := fun e => h (e ▸ hi)
    simp [hp i hi,mark_off ne]
  · intro w
    rw [G.bd_xor p (fun i => mark j i), bp, G.bd_single]
    rw [Bool.xor_comm (mark w (G.l j))]
    simp [Bool.xor_assoc]

def toggle (x d : Bool × Bool) (on : Bool) := if on then kadd x d else x

theorem toggle_zero (x y z d : Bool × Bool) (a b c : Bool)
    (h : zeroAt x y z) (g : (a ^^ b ^^ c) = false) :
    zeroAt (toggle x d a) (toggle y d b) (toggle z d c) := by
  have rule : ∀ (l m n r i j k : Bool), (l ^^ m ^^ n) = false →
      (i ^^ j ^^ k) = false →
      ((if i then l ^^ r else l) ^^ (if j then m ^^ r else m) ^^
      (if k then n ^^ r else n)) = false := by decide
  have fst := rule x.1 y.1 z.1 d.1 a b c (congrArg Prod.fst h) g
  have snd := rule x.2 y.2 z.2 d.2 a b c (congrArg Prod.snd h) g
  cases a <;> cases b <;> cases c <;> exact Prod.ext fst snd

theorem toggle_hue (a d : Hue) (b : Bool) :
    toggle a.bits d.bits b = kz ↔ a = d ∧ b = true := by
  cases a <;> cases d <;> cases b <;> simp [toggle,Hue.bits,kz,kadd]

/-- Toggle along an even set containing e as the only edge of its color. -/
theorem white_of_access {f : E → Hue} (t : G.Tait f) (e : E)
    (h : G.Access f (f e) (G.l e) (G.r e)) : G.White e := by
  obtain ⟨p,hp,bp⟩ := h
  let q := fun i => p i ^^ mark e i
  have even (v : V) : G.bd q v = false := by
    dsimp [q]
    rw [G.bd_xor p (fun i => mark e i),bp,G.bd_single,Bool.xor_self]
  refine ⟨fun i => toggle (f i).bits (f e).bits (q i), ?_, ?_⟩
  · exact fun v => toggle_zero _ _ _ _ _ _ _ (t.flow v) (even v)
  · intro j
    rw [toggle_hue]
    constructor
    · rintro ⟨he,hj⟩
      simpa [q,hp j he,mark,eq_comm] using hj
    · rintro rfl
      simp [q,hp j rfl]

/-- Swap the two other colors on the component of the left endpoint.
The edge e itself keeps its color. -/
def swap (e : E) (f : E → Hue) (j : E) : Hue :=
  if G.Access f (f e) (G.l e) (G.l j) then (f e).flip (f j) else f j

@[simp] theorem swap_fixed (e : E) (f : E → Hue) : G.swap e f e = f e := by
  simp [swap]

theorem swap_mask (e : E) (f : E → Hue) (j : E) : G.swap e f j = f e ↔ f j = f e := by
  unfold swap
  split <;> simp

theorem swap_twice (e : E) (f : E → Hue) : G.swap e (G.swap e f) = f := by
  funext j
  have m := G.access_ext (G.swap_mask e f) (G.l e) (G.l j)
  rw [swap,G.swap_fixed,m]
  by_cases h : G.Access f (f e) (G.l e) (G.l j) <;> simp [swap,h]

theorem swap_at (e : E) (f : E → Hue) {v : V} {j : E} (hj : G.At v j) :
    G.swap e f j =
      if G.Access f (f e) (G.l e) v then (f e).flip (f j) else f j := by
  by_cases h : f j = f e
  · simp [swap,h]
  · rcases hj with rfl|rfl
    · rfl
    · simp only [swap,G.access_ends (G.l e) h]

theorem swap_tait {f : E → Hue} (e : E) (t : G.Tait f) : G.Tait (G.swap e f) := by
  intro v
  have ha : G.At v (G.a v) := (G.inc v _).mp (Or.inl rfl)
  have hb : G.At v (G.b v) := (G.inc v _).mp (Or.inr (Or.inl rfl))
  have hc : G.At v (G.c v) := (G.inc v _).mp (Or.inr (Or.inr rfl))
  rw [G.swap_at e f ha,G.swap_at e f hb,G.swap_at e f hc]
  split
  · have inj (x y : Hue) (he : (f e).flip x = (f e).flip y) : x = y := by
      simpa using congrArg (f e).flip he
    obtain ⟨ab,bc,ac⟩ := t v
    exact ⟨fun h => ab (inj _ _ h),fun h => bc (inj _ _ h),fun h => ac (inj _ _ h)⟩
  · exact t v

def Flanks (e i j : E) :=
  i ≠ e ∧ j ≠ e ∧
  ((G.At (G.l e) i ∧ G.At (G.r e) j) ∨ (G.At (G.l e) j ∧ G.At (G.r e) i))

theorem swap_opp {e i j : E} {f : E → Hue} (t : G.Tait f)
    (q : ¬G.Access f (f e) (G.l e) (G.r e))
    (a : G.Flanks e i j) : G.swap e f i = G.swap e f j ↔ f i ≠ f j := by
  have l : G.At (G.l e) e := Or.inl rfl
  have r : G.At (G.r e) e := Or.inr rfl
  have p := G.access_self f (f e) (G.l e)
  rcases a with ⟨hi,hj,⟨il,jr⟩|⟨jl,ir⟩⟩
  · rw [G.swap_at e f il,G.swap_at e f jr, if_pos p, if_neg q]
    exact Hue.flip_comp _ _ _ (G.color_ne t il l hi) (G.color_ne t jr r hj)
  · rw [G.swap_at e f ir,G.swap_at e f jl, if_pos p, if_neg q,eq_comm,ne_comm]
    exact Hue.flip_comp _ _ _ (G.color_ne t jl l hj) (G.color_ne t ir r hi)
end
end Cubic
end Removable
