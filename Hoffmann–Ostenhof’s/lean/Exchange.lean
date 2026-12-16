import Std

/-! The two-label parity argument for a circuit of an exchanged 2-factor.
Each oriented edge is recorded by the labels at its two incidences.
A mark means that those labels differ. At each vertex, the incoming
and outgoing labels must differ. The second parameter of Follows is
the label required at the start, the third is required on continuation. -/
namespace Removable.Exchange

abbrev EdgeLabels := Bool × Bool

def Follows : List EdgeLabels → Bool → Bool → Prop
  | [], a, b => a = b
  | h::t, a, b => h.1 = a ∧ Follows t (!h.2) b

def marks : List EdgeLabels → Nat
  | [] => 0
  | h::t => (h.1 ^^ h.2).toNat + marks t

theorem parity (l : List EdgeLabels) (a b : Bool) (w : Follows l a b) :
    l.length % 2 = (marks l + (a ^^ b).toNat) % 2 := by
  induction l generalizing a with
  | nil =>
    change a = b at w
    subst a
    cases b <;> rfl
  | cons h t ih =>
    obtain ⟨u,v⟩ := h
    change u = a ∧ Follows t (!v) b at w
    obtain ⟨rfl,tail⟩ := w
    have step := ih _ tail
    simp only [List.length_cons, marks]
    cases u <;> cases v <;> cases b <;> simp at step ⊢ <;> omega

theorem circuit (l : List EdgeLabels) (a : Bool) (w : Follows l a a) :
    l.length % 2 = marks l % 2 := by
  have h := parity l a a w
  simpa using h

#print axioms circuit
end Removable.Exchange
