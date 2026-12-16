/- Removing the padded goods, with an arbitrary subset of the ten slots
   active. Inactive goods retain all deletion requirements until the
   allocation is projected back. -/
import Dyadic
open Ten Ten.Semantics Ten.Exchange Ten.Source Ten.Rename
namespace Ten.Dyadic

def pad (m : Nat) (w : Weights) : Weights :=
  fun j => if 2^(j%10) ∈ items m then w j else 0

def restrict (m : Nat) (x : Allocation) : Allocation := fun j => x j &&& m

theorem cut_sub (a b : Nat) : Under (a &&& b) a :=
  fun k h => (both (by rw [Nat.testBit_and] at h; exact h :
    (a.testBit k && b.testBit k) = true)).1
theorem cut_sub' (a b : Nat) : Under (a &&& b) b :=
  fun k h => (both (by rw [Nat.testBit_and] at h; exact h :
    (a.testBit k && b.testBit k) = true)).2

theorem cut_union (a b m : Nat) :
    (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro k
  cases e : m.testBit k <;> simp [Nat.testBit_and,Nat.testBit_or,e]

theorem cut_one {g : Nat} (m : Nat) (hg : g ∈ goods) :
    g &&& m = if g ∈ items m then g else 0 := by
  split
  · rename_i h; exact under_and.mp (item_iff.mp h).2
  · rename_i h
    apply apart_mask.mp
    apply apart_items (one_info hg).2.1
    intro t ht
    rw [(atom (item_iff.mp ht).1 hg).mp ht]; exact h

theorem cut_bound {m : Nat} (hm : m < 1024) (a : Nat) : a &&& m < 1024 :=
  Nat.and_lt_two_pow (n:=10) a hm

theorem cut_score (w : Weights) {i : Nat} (hi : i ∈ N) (m a : Nat) (ha : a < 1024) :
    scores (pad m w) i a = scores w i (a &&& m) := by
  induction a using Nat.strongInductionOn with
  | ind a ih =>
    by_cases e : a = 0
    · simp [e,scores_zero]
    obtain ⟨g,hg⟩ := take_item ha e
    have hs := (item_iff.mp hg).1
    have lt : a-g < a := Nat.sub_lt (Nat.pos_of_ne_zero e) (one_info hs).1
    have recStep := ih _ lt (Nat.lt_trans lt ha)
    obtain ⟨_,ap,eq,_⟩ := delete_split ha hg
    have l := score_add (pad m w) i ap
    have u := score_add w i (ap.small (cut_sub _ m) (cut_sub _ m))
    rw [eq,recStep] at l
    rw [← cut_union,eq,cut_one m hs] at u
    rw [l,u]
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hs
    have hj : j < 10 := by
      have ok : (List.range 10).all (fun k => decide (k < 10)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp ok j mem)
    rw [singleton_score _ _ _ hi hj]
    unfold pad
    rw [show (10*i+j)%10 = j by omega]
    split
    · rw [singleton_score _ _ _ hi hj]
    · rw [scores_zero]

theorem cut_delete {g a m : Nat} (ha : a < 1024) (hm : m < 1024)
    (mem : g ∈ items (a &&& m)) :
    g ∈ items a ∧ (a-g) &&& m = (a &&& m) - g := by
  obtain ⟨hs,s⟩ := item_iff.mp mem
  have hg := item_iff.mpr ⟨hs,s.trans (cut_sub a m)⟩
  have ok := item_iff.mpr ⟨hs,s.trans (cut_sub' a m)⟩
  obtain ⟨_,ap,eq,_⟩ := delete_split ha hg
  have e := cut_union (a-g) g m
  rw [eq,cut_one m hs,if_pos ok,or_sum (cut_bound hm _) (one_info hs).2.1
    (ap.small (cut_sub _ _) (Under.refl _))] at e
  exact ⟨hg,by rw [e,Nat.add_sub_cancel]⟩

theorem cut_legal {x : Allocation} (hx : legal x = true) {m : Nat} (hm : m < 1024) :
    legal (restrict m x) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨decide_eq_true (cut_bound hm _),List.all_eq_true.mpr ?_⟩
  intro j hj
  by_cases eq : i = j
  · simp [eq]
  · apply (Bool.or_eq_true _ _).mpr
    exact .inr ((beq_iff_eq _ _).mpr (apart_mask.mp
      ((disjoint hx hi hj eq).small (cut_sub _ _) (cut_sub _ _))))

theorem cut_full {x : Allocation} (full : filled x = true) {m : Nat} (hm : m < 1024) :
    occupied (restrict m x) = m := by
  have e : occupied (restrict m x) = occupied x &&& m := by
    simp only [occupied,restrict,cut_union]
  rw [e,(occ_all x).mp full]
  apply Nat.eq_of_testBit_eq
  intro k
  cases h : m.testBit k with
  | true => simp [h,all_under hm k h]
  | false => simp [h]

theorem four_small (docs : List File) (test : approved docs = true)
    (w : Weights) (hw : ∀ k, 0 ≤ w k) (m : Nat) (hm : m < 1024) :
    ∃ x, legal x = true ∧ occupied x = m ∧
      ∀ i, i ∈ N → ∀ j, j ∈ N → ∀ g, g ∈ items (x j) →
        scores w i (x j - g) ≤ scores w i (x i) := by
  have pos : ∀ k, 0 ≤ pad m w k := by
    intro k
    unfold pad; split
    · exact hw k
    · exact Int.le_refl _
  obtain ⟨x,ok,full,ef⟩ := four_ten docs test _ pos
  refine ⟨restrict m x,cut_legal ok hm,cut_full full hm,?_⟩
  intro i hi j hj g hg
  obtain ⟨mem,eq⟩ := cut_delete (bounded ok j hj) hm hg
  have hs := Nat.lt_of_le_of_lt (Nat.sub_le (x j) g) (bounded ok j hj)
  have q := ef i hi j hj g mem
  rw [cut_score w hi m _ hs,cut_score w hi m _ (bounded ok _ hi),eq] at q
  exact q

/-- Any subset of the ten goods, including the empty set, and arbitrary
    nonnegative real values specified by successive binary prefixes. -/
theorem four_up_to_ten (docs : List File) (test : approved docs = true)
    (v : Profile) (m : Nat) (hm : m < 1024) :
    ∃ x, legal x = true ∧ occupied x = m ∧
      ∀ i, i ∈ N → ∀ j, j ∈ N → ∀ g, g ∈ items (x j) → Le v i (x j - g) (x i) := by
  obtain ⟨n,level⟩ := common_level v
  obtain ⟨x,hx,full,ef⟩ := four_small docs test (atLevel v n) (fun j => (v j).nonnegative n) m hm
  refine ⟨x,hx,full,?_⟩
  intro i hi j hj g hg
  have hi' : i < 4 := by simp [N] at hi; omega
  exact level i hi' _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (bounded hx _ hj)) _
    (bounded hx _ hi) (ef i hi j hj g hg)

#print axioms four_small
#print axioms four_up_to_ten
end Ten.Dyadic
