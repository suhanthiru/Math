/- The interface between the mathematical cycle reduction and the finite proof.
   The function candidates is an untrusted enumeration. Every proposed fact
   goes through admissible, whose soundness is proved here. -/
import Document
open Ten Ten.Semantics
namespace Ten.Pattern

structure State where
  x : Array Mask
  tags : Array Nat
  order : Nat
  prior : Bool

def State.old (s : State) : Allocation := fun i => s.x[i]!
def State.prev (s : State) (j : Nat) := (j+s.tags.size-1)%s.tags.size
def State.claim (s : State) (j : Nat) : Prop := j < s.tags.size ∧ 0 < s.tags[j]!
def State.parcel (s : State) (j : Nat) :=
  ((items (s.old j)).take s.tags[j]!).foldl (·+·) 512
def State.observer (s : State) (j : Nat) :=
  if j < s.tags.size && s.tags[j]! > 0 then s.prev j
  else if s.order = 4 then j else s.order

/-- Membership of a labelled cycle region, in terms of physical comparisons.
There are no tree, acyclicity, or global preference assumptions here. -/
structure Fits (s : State) (u : Values) : Prop where
  old : EFX u s.old
  sorted : 0 < s.tags.size → ∀ j, j ∈ N → ∀ a, a ∈ items (s.old j) → ∀ b, b ∈ items (s.old j) →
      a < b → u (s.observer j) b < u (s.observer j) a
  envy : ∀ j, j ∈ N → j < s.tags.size → s.tags[j]! = 0 →
      u (s.prev j) (s.old (s.prev j)) < u (s.prev j) (s.old j)
  preferred : ∀ j, j ∈ N → s.claim j →
      u (s.prev j) (s.old (s.prev j)) < u (s.prev j) (s.parcel j)
  source : ∀ j, j ∈ N → s.claim j → ∀ i, i ∈ N → i ≠ j → u i (s.old j) ≤ u i (s.old i)
  minimal : ∀ j, j ∈ N → s.claim j → ∀ t, t < 512 → t &&& s.old j = t →
      pop t < s.tags[j]! → ∀ i, i ∈ N → u i (512+t) ≤ u i (s.old i)

def Order (π : List Nat) : Prop :=
  (∀ i, i ∈ π ↔ i ∈ N) ∧ ∃ k, k ∈ List.range 24 ∧ k < 24 ∧ π = ords[k]!.toList

inductive Fact
  | priority
  | sort (j a b : Nat)
  | delete (j i g : Nat)
  | ordinary (j : Nat)
  | preference (j : Nat)
  | source (j i : Nat)
  | minimum (j i t : Nat)

def row (s : State) : Fact → List Relation
  | .priority => (List.range 24).map fun k => .order k true
  | .sort j a b => [.gt (s.observer j) a b]
  | .delete j i g => [.gt i (s.old i) (s.old j - g)]
  | .ordinary j => [.gt (s.prev j) (s.old j) (s.old (s.prev j))]
  | .preference j => [.gt (s.prev j) (s.parcel j) (s.old (s.prev j))]
  | .source j i => [.gt i (s.old i) (s.old j)]
  | .minimum _ i t => [.gt i (s.old i) (512+t)]

def admissible (s : State) : Fact → Bool
  | .priority => s.prior
  | .sort j a b => decide (j ∈ N ∧ a ∈ items (s.old j) ∧ b ∈ items (s.old j) ∧
       a < b ∧ b < 1024 ∧ s.observer j ∈ N ∧ 0 < s.tags.size)
  | .delete j i g => decide (j ∈ N ∧ i ∈ N ∧ i ≠ j ∧ g ∈ items (s.old j) ∧
       s.old i ≠ s.old j - g)
  | .ordinary j => decide (j ∈ N ∧ j < s.tags.size ∧ s.tags[j]! = 0 ∧ s.prev j ∈ N)
  | .preference j => decide (j ∈ N ∧ j < s.tags.size ∧ 0 < s.tags[j]! ∧
       s.prev j ∈ N ∧ s.parcel j < 1024)
  | .source j i => decide (j ∈ N ∧ j < s.tags.size ∧ 0 < s.tags[j]! ∧
       i ∈ N ∧ i ≠ j ∧ s.old i ≠ s.old j)
  | .minimum j i t => decide (j ∈ N ∧ j < s.tags.size ∧ 0 < s.tags[j]! ∧
       i ∈ N ∧ t < 512 ∧ t &&& s.old j = t ∧ pop t < s.tags[j]! ∧ s.old i ≠ 512+t)

theorem strict {u : Values} (hd : distinct u) {i a b : Nat}
    (hi : i ∈ N) (ha : a < 1024) (hb : b < 1024) (ne : a ≠ b)
    (h : u i b ≤ u i a) : Relation.holds u π (.gt i a b) := by
  have hne := hd i hi a b ha hb ne
  exact ⟨hi,ha,hb,by omega⟩

theorem fact_sound {s : State} {u : Values} {π : List Nat}
    (hx : legal s.old = true) (hd : distinct u) (hf : Fits s u) (ho : Order π)
    (f : Fact) (ok : admissible s f = true) :
    ∃ r, r ∈ row s f ∧ r.holds u π := by
  cases f with
  | priority =>
    obtain ⟨k,hk,hk',hp⟩ := ho.2
    exact ⟨.order k true,List.mem_map.mpr ⟨k,hk,rfl⟩,hk',fun _ => hp,fun _ => rfl⟩
  | sort j a b =>
    obtain ⟨hj,ha,hb,hab,hlt,hi,hn⟩ := of_decide_eq_true ok
    exact ⟨_,List.mem_cons.mpr (.inl rfl),hi,Nat.lt_trans hab hlt,hlt,
           hf.sorted hn j hj a ha b hb hab⟩
  | delete j i g =>
    obtain ⟨hj,hi,hij,hg,ne⟩ := of_decide_eq_true ok
    have hlt := Nat.lt_of_le_of_lt (Nat.sub_le (s.old j) g) (bounded hx j hj)
    exact ⟨_,List.mem_cons.mpr (.inl rfl),strict hd hi (bounded hx i hi) hlt ne
           (hf.old i hi j hj hij g hg)⟩
  | ordinary j =>
    obtain ⟨hj,hc,hz,hp⟩ := of_decide_eq_true ok
    exact ⟨_,List.mem_cons.mpr (.inl rfl),hp,bounded hx j hj,bounded hx _ hp,
           hf.envy j hj hc hz⟩
  | preference j =>
    obtain ⟨hj,hc,hr,hp,hlt⟩ := of_decide_eq_true ok
    exact ⟨_,List.mem_cons.mpr (.inl rfl),hp,hlt,bounded hx _ hp,
           hf.preferred j hj ⟨hc,hr⟩⟩
  | source j i =>
    obtain ⟨hj,hc,hr,hi,hij,ne⟩ := of_decide_eq_true ok
    exact ⟨_,List.mem_cons.mpr (.inl rfl),strict hd hi (bounded hx i hi) (bounded hx j hj) ne
           (hf.source j hj ⟨hc,hr⟩ i hi hij)⟩
  | minimum j i t =>
    obtain ⟨hj,hc,hr,hi,ht,hs,hpop,ne⟩ := of_decide_eq_true ok
    have hlt : 512+t < 1024 := by omega
    exact ⟨_,List.mem_cons.mpr (.inl rfl),strict hd hi (bounded hx i hi) hlt ne
           (hf.minimal j hj ⟨hc,hr⟩ t ht hs hpop i hi)⟩

def candidates (s : State) : List Fact := Id.run do
  let mut db := [Fact.priority]
  for j in N do
    let b := s.old j
    if j < s.tags.size then
      if s.tags[j]! == 0 then db := .ordinary j :: db
      else
        db := .preference j :: db
        for i in N do
          if i != j then db := .source j i :: db
        for t in [:512] do
          if t &&& b == t && pop t < s.tags[j]! then
            for i in N do db := .minimum j i t :: db
    for g in items b do
      for h in items b do
        if g < h then db := .sort j g h :: db
      for i in N do
        if i != j then db := .delete j i g :: db
  return db

def context (s : State) : Assumptions := ((candidates s).filter (admissible s)).map (row s)

theorem context_sound {s : State} {u : Values} {π : List Nat}
    (hx : legal s.old = true) (hd : distinct u) (hf : Fits s u) (ho : Order π) :
    realizes u π (context s) := by
  intro l hl
  obtain ⟨f,hm,rfl⟩ := List.mem_map.mp hl
  exact fact_sound hx hd hf ho f (List.mem_filter.mp hm).2

def checks (s : State) (ls : List Line) : Bool := acceptsFile s.old (context s) ls

theorem cycle_excluded {s : State} {w : Weights} {π : List Nat}
    (hw : ∀ j, 0 ≤ w j) (hd : distinct (scores w))
    (hf : Fits s (scores w)) (ho : Order π)
    (ls : List Line) (ok : checks s ls = true) :
    ¬ terminal (scores w) s.old π := by
  have hx : legal s.old = true := (both (both ok).1).1
  exact file_sound hw hd ho.1 (context s) ls (context_sound hx hd hf ho) ok

#print axioms cycle_excluded
end Ten.Pattern
