/- Boolean checks on the actual physical layout in each replayed header. -/
import Layout
open Ten Ten.Semantics Ten.Exchange Ten.Rename Ten.Pattern Ten.Layout
namespace Ten.Inventory

def frontOK (s : State) (j : Nat) : Bool :=
  (s.parcel j == 512 + front s j) &&
  ((front s j &&& s.old j == front s j) &&
  ((pop (front s j) == s.tags[j]!) &&
    (items (front s j)).all fun g =>
      (items (s.old j ^^^ front s j)).all fun t => g < t))

def vertexOK (s : State) (j : Nat) : Bool :=
  s.old j < 512 && (decide (s.observer j ∈ N) &&
    if j < s.tags.size then
      decide (s.prev j ∈ N) && (if 0 < s.tags[j]! then frontOK s j else true)
    else true)

def geometry (s : State) : Bool :=
  legal s.old && ((s.tags.size == 0 || pop (occupied s.old) == 9) && N.all (vertexOK s))

theorem geometry_sound (s : State) (h : geometry s = true) : Geometry s := by
  have vertex : ∀ j, j ∈ N → vertexOK s j = true := List.all_eq_true.mp (both (both h).2).2
  have claim : ∀ j, j ∈ N → s.claim j → frontOK s j = true := by
    intro j hj c
    have g := (both (both (vertex j hj)).2).2
    rw [if_pos c.1] at g
    have e := (both g).2
    rwa [if_pos c.2] at e
  refine ⟨(both h).1,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj; exact of_decide_eq_true (both (vertex j hj)).1
  · intro j hj; exact of_decide_eq_true (both (both (vertex j hj)).2).1
  · intro j hj lt
    have g := (both (both (vertex j hj)).2).2
    rw [if_pos lt] at g
    exact of_decide_eq_true (both g).1
  · intro n
    rcases eitherB (both (both h).2).1 with zero|nine
    · exact False.elim (Nat.ne_of_gt n ((beq_iff_eq _ _).mp zero))
    · exact (beq_iff_eq _ _).mp nine
  · intro j hj c; exact (beq_iff_eq _ _).mp (both (claim j hj c)).1
  · intro j hj c; exact under_and.mpr ((beq_iff_eq _ _).mp (both (both (claim j hj c)).2).1)
  · intro j hj c; exact (beq_iff_eq _ _).mp (both (both (both (claim j hj c)).2).2).1
  · intro j hj c g hg t ht
    have all := (both (both (both (claim j hj c)).2).2).2
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all g hg) t ht)

#print axioms geometry_sound
end Ten.Inventory
