import Network.Kempe
import Selection.Base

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
