/- Exact coverage, occupied size, and the available goods. -/
import Bijection
open Ten Ten.Semantics Ten.Exchange Ten.Source
namespace Ten.Rename

def occupied (x : Allocation) := (x 0 ||| x 1) ||| (x 2 ||| x 3)
def spare (x : Allocation) := 1023 ^^^ occupied x

variable {x : Allocation} {w : Weights} {π : List Nat}

theorem occ_lt (hx : legal x = true) : occupied x < 1024 :=
  Nat.or_lt_two_pow (n:=10)
    (Nat.or_lt_two_pow (n:=10) (bounded hx 0 (by decide)) (bounded hx 1 (by decide)))
    (Nat.or_lt_two_pow (n:=10) (bounded hx 2 (by decide)) (bounded hx 3 (by decide)))

theorem occ_count (hx : legal x = true) :
    pop (occupied x) = pop (x 0) + pop (x 1) + (pop (x 2) + pop (x 3)) := by
  have a : Apart (x 0 ||| x 1) (x 2 ||| x 3) := by
    apply union_apart <;> apply disjoint hx <;> decide
  unfold occupied
  rw [pop_add a,pop_add (disjoint hx (i:=0) (j:=1) (by decide) (by decide) (by decide)),
    pop_add (disjoint hx (i:=2) (j:=3) (by decide) (by decide) (by decide))]

theorem occ_mem (x : Allocation) (g : Nat) :
    g ∈ items (occupied x) ↔ ∃ i, i ∈ N ∧ g ∈ items (x i) := by
  simp only [occupied,in_union]
  constructor
  · rintro ((a|a)|(a|a))
    · exact ⟨0,by decide,a⟩
    · exact ⟨1,by decide,a⟩
    · exact ⟨2,by decide,a⟩
    · exact ⟨3,by decide,a⟩
  · rintro ⟨i,hi,h⟩
    simp [N] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp [h]

theorem occ_all (x : Allocation) : filled x = true ↔ occupied x = 1023 := by
  have e : N.foldl (fun a i => a ||| x i) 0 = occupied x := by
    change (((0 ||| x 0) ||| x 1) ||| x 2) ||| x 3 = (x 0 ||| x 1) ||| (x 2 ||| x 3)
    apply Nat.eq_of_testBit_eq
    intro k
    simp [Nat.testBit_or,Bool.or_assoc]
  simp [filled,e]

theorem all_items : items 1023 = goods := by decide

theorem filled_iff (hx : legal x = true) :
    filled x = true ↔ ∀ g, g ∈ goods → ∃ i, i ∈ N ∧ g ∈ items (x i) := by
  rw [occ_all]
  constructor
  · intro h g hg
    rw [← occ_mem,h,all_items]; exact hg
  · intro h
    apply mask_ext (occ_lt hx) (by decide)
    intro g
    rw [all_items]
    exact ⟨fun hg => (item_iff.mp hg).1,fun hg => (occ_mem x g).mpr (h g hg)⟩

theorem all_under {a : Nat} (ha : a < 1024) : Under a 1023 := by
  apply under_items ha
  intro g m
  rw [all_items]
  exact (item_iff.mp m).1

theorem leftovers (hx : legal x = true) :
    spare x < 1024 ∧ Apart (spare x) (occupied x) ∧ spare x ||| occupied x = 1023 ∧
      pop (spare x) + pop (occupied x) = 10 := by
  obtain ⟨sub,ap,eq⟩ := partition (all_under (occ_lt hx))
  have ct := pop_add ap
  rw [eq,show pop 1023 = 10 by decide] at ct
  exact ⟨Nat.lt_of_le_of_lt (sub.le (by decide)) (by decide),ap,eq,ct.symm⟩

theorem free_good (hx : legal x = true) (hf : filled x = false) :
    ∃ g, g ∈ goods ∧ ∀ i, i ∈ N → g ∉ items (x i) := by
  apply Classical.byContradiction
  intro no
  have full : filled x = true := by
    apply (filled_iff hx).mpr
    intro g hg
    apply Classical.byContradiction
    intro ne
    exact no ⟨g,hg,fun i hi m => ne ⟨i,hi,m⟩⟩
  simp [hf] at full

theorem occ_nine (hx : legal x = true) (hf : filled x = false) :
    pop (occupied x) ≤ 9 := by
  obtain ⟨hs,_,he,ct⟩ := leftovers hx
  have ne : spare x ≠ 0 := by
    intro h
    have e := (occ_all x).mpr (by simpa [h] using he)
    simp [hf] at e
  have hp := positive_pop hs ne
  omega

theorem nonempty (h : Maximal w x π) (j : Nat) (hj : j ∈ N) : 0 < pop (x j) := by
  apply positive_pop (bounded h.valid _ hj)
  intro e
  obtain ⟨g,hg,hn⟩ := free_good h.valid (h.stop x h.valid h.old).1
  obtain ⟨pos,lt,_⟩ := one_info hg
  have safe : Safe (scores w) x g := by
    intro i _ t ht
    have et := (atom (item_iff.mp ht).1 hg).mp ht
    rw [et,Nat.sub_self,scores_zero]
    exact scores_nonneg h.weights _ _
  have ap : ∀ i, i ∈ N → i ≠ j → Apart g (x i) := by
    intro i hi _
    apply apart_items lt
    intro t ht
    rw [(atom (item_iff.mp ht).1 hg).mp ht]
    exact hn i hi
  have ub := individually h j hj g lt safe ap
  rw [e,scores_zero] at ub
  have ne := h.generic j hj g 0 lt (by decide) (Nat.ne_of_gt pos)
  rw [scores_zero] at ne
  have lb := scores_nonneg h.weights j g
  exact ne (Int.le_antisymm ub lb)
#print axioms nonempty
#print axioms occ_nine
end Ten.Rename
