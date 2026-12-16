import Network.Long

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
