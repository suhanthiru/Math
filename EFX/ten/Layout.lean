/- Describe how a state in the finite ledger presents one maximal physical
   allocation. The state also specifies how to sort every bundle. -/
import Assemble
open Ten Ten.Semantics Ten.Exchange Ten.Source Ten.Rename Ten.Pattern Ten.Select
namespace Ten.Layout

variable {x : Allocation} {w : Weights} {π : List Nat}

structure Entry (u : Values) (x : Allocation) (j i r : Nat) : Prop where
  agent : i ∈ N
  other : i ≠ j
  small : pop r < pop (x j)
  ordinary : pop r = 0 → u i (x i) < u i (x j)
  claim : 0 < pop r → Choice u x j i r

def Arrows (u : Values) (x : Allocation) (pred part : Nat → Nat) : Prop :=
  ∀ j, j ∈ N → Entry u x j (pred j) (part j)

theorem incoming (h : Maximal w x π) (free : LastFree x) :
    ∃ pred part, Arrows (scores w) x pred part := by
  have one : ∀ j, ∃ q : Nat × Nat, j ∈ N → Entry (scores w) x j q.1 q.2 := by
    intro j
    by_cases hj : j ∈ N
    · by_cases seen : ∃ i, i ∈ N ∧ scores w i (x i) < scores w i (x j)
      · obtain ⟨i,hi,lt⟩ := seen
        have ne : i ≠ j := by intro e; subst j; exact (Int.lt_irrefl _) lt
        refine ⟨(i,0),fun _ => ⟨hi,ne,?_,fun _ => lt,?_⟩⟩
        · change pop 0 < pop (x j)
          rw [show pop 0 = 0 by decide]
          exact Ten.Rename.nonempty h j hj
        · intro bad
          exact False.elim ((by decide : ¬ 0 < pop 0) bad)
      · have quiet : Quiet (scores w) x j := fun i hi =>
          Int.not_lt.mp (fun l => seen ⟨i,hi,l⟩)
        obtain ⟨i,r,c⟩ := Ten.Select.choose h free j hj quiet
        exact ⟨(i,r),fun _ => ⟨c.agent,c.other,c.size.2,
          fun e => False.elim (Nat.ne_of_gt c.size.1 e),fun _ => c⟩⟩
    · exact ⟨(0,0),fun m => False.elim (hj m)⟩
  exact ⟨fun j => (Classical.choose (one j)).1,fun j => (Classical.choose (one j)).2,
    fun j hj => Classical.choose_spec (one j) hj⟩

def front (s : State) (j : Nat) := s.parcel j - 512

structure Geometry (s : State) : Prop where
  legalOld : legal s.old = true
  free : LastFree s.old
  observer : ∀ j, j ∈ N → s.observer j ∈ N
  prev : ∀ j, j ∈ N → j < s.tags.size → s.prev j ∈ N
  count : 0 < s.tags.size → pop (occupied s.old) = 9
  parcel : ∀ j, j ∈ N → s.claim j → s.parcel j = 512 + front s j
  sub : ∀ j, j ∈ N → s.claim j → Under (front s j) (s.old j)
  card : ∀ j, j ∈ N → s.claim j → pop (front s j) = s.tags[j]!
  before : ∀ j, j ∈ N → s.claim j → ∀ g, g ∈ items (front s j) →
    ∀ t, t ∈ items (s.old j ^^^ front s j) → g < t

structure Presents (s : State) (ρ : Bij N) (x : Allocation) (pred part : Nat → Nat) : Prop where
  size : ∀ j, j ∈ N → pop (s.old j) = pop (x (ρ.f j))
  owner : ∀ j, j ∈ N → j < s.tags.size → ρ.f (s.prev j) = pred (ρ.f j)
  tag : ∀ j, j ∈ N → j < s.tags.size → s.tags[j]! = pop (part (ρ.f j))

variable {s : State} {ρ : Bij N} {pred part : Nat → Nat}

theorem claimed (a : Arrows (scores w) x pred part)
    (m : Presents s ρ x pred part) {j : Nat} (hj : j ∈ N) (c : s.claim j) :
    Choice (scores w) x (ρ.f j) (ρ.f (s.prev j)) (part (ρ.f j)) := by
  rw [m.owner j hj c.1]
  exact (a _ (ρ.fwd _ hj)).claim (by rw [← m.tag j hj c.1]; exact c.2)

theorem observer_pred {j : Nat} (c : s.claim j) : s.observer j = s.prev j := by
  simp [State.observer,c.1,c.2]

def Local (s : State) (ρ : Bij N) (x : Allocation) (part : Nat → Nat) (w : Weights)
    (j : Nat) (f : Nat → Nat) : Prop :=
  Match (s.old j) (x (ρ.f j)) f ∧ Sorted (scores w) (ρ.f (s.observer j)) (s.old j) f ∧
    (s.claim j → Match (front s j) (part (ρ.f j)) f)

theorem localized (h : Maximal w x π) (a : Arrows (scores w) x pred part)
    (geo : Geometry s) (m : Presents s ρ x pred part) :
    ∃ fs : Nat → Nat → Nat, ∀ j, j ∈ N → Local s ρ x part w j (fs j) := by
  have one : ∀ j, ∃ f, j ∈ N → Local s ρ x part w j f := by
    intro j
    by_cases hj : j ∈ N
    · have left := bounded geo.legalOld _ hj
      have right := bounded h.valid _ (ρ.fwd j hj)
      by_cases c : s.claim j
      · have witness := claimed a m hj c
        have card := (geo.card _ hj c).trans (m.tag j hj c.1)
        obtain ⟨f,match1,sort,match2⟩ := prefix_match h.weights h.generic witness.agent
          left right (m.size _ hj) (geo.sub _ hj c) witness.part card
          (geo.before _ hj c) witness.top
        exact ⟨f,fun _ => ⟨match1,by rw [observer_pred c]; exact sort,fun _ => match2⟩⟩
      · obtain ⟨f,m1,sorted⟩ := matching h.weights h.generic (ρ.fwd _ (geo.observer _ hj))
          left right (m.size _ hj)
        exact ⟨f,fun _ => ⟨m1,sorted,fun u => False.elim (c u)⟩⟩
    · exact ⟨id,fun t => False.elim (hj t)⟩
  exact ⟨fun j => Classical.choose (one j),fun j => Classical.choose_spec (one j)⟩

#print axioms incoming
#print axioms localized
end Ten.Layout
