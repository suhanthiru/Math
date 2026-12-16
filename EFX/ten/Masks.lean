/- Bit mask facts and the safety test used by the exchanges. -/
import Progress
open Ten Ten.Semantics Ten.Progress
namespace Ten.Exchange

def Under (a b : Mask) : Prop := ∀ g, a.testBit g = true → b.testBit g = true
def Apart (a b : Mask) : Prop :=
  ∀ g, a.testBit g = true → b.testBit g = true → False

theorem apart_mask {a b : Mask} : Apart a b ↔ a &&& b = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro g
    have hn := h g
    rw [Nat.testBit_and]
    cases ha : a.testBit g <;> cases hb : b.testBit g <;>
      first | simp | exact False.elim (hn ha hb)
    exact False.elim (hn ha hb)
  · intro he g ha hb
    have h := congrArg (fun t : Nat => t.testBit g) he
    simp [Nat.testBit_and,ha,hb] at h

theorem Apart.symm {a b : Mask} (h : Apart a b) : Apart b a :=
  fun g x y => h g y x

theorem Apart.small {a b x y : Mask}
    (h : Apart a b) (hx : Under x a) (hy : Under y b) : Apart x y :=
  fun g gx gy => h g (hx g gx) (hy g gy)

theorem Under.refl (a : Mask) : Under a a := fun _ h => h

theorem disjoint {x : Allocation} (hx : legal x = true)
    {i j : Nat} (hi : i ∈ N) (hj : j ∈ N) (ne : i ≠ j) : Apart (x i) (x j) := by
  have h := List.all_eq_true.mp (both (List.all_eq_true.mp hx _ hi)).2 _ hj
  exact apart_mask.mpr (by simpa [ne] using h)

theorem union_apart {a b c d : Mask} (ac : Apart a c) (ad : Apart a d)
    (bc : Apart b c) (bd : Apart b d) : Apart (a ||| b) (c ||| d) := by
  intro g ha hc
  rw [Nat.testBit_or] at ha hc
  rcases eitherB ha with aa|bb <;> rcases eitherB hc with cc|dd
  · exact ac g aa cc
  · exact ad g aa dd
  · exact bc g bb cc
  · exact bd g bb dd

theorem score_add (w : Weights) (i : Nat) {a b : Mask} (ab : Apart a b) :
    scores w i (a ||| b) = scores w i a + scores w i b := by
  have aux : ∀ xs, dot (present i (a ||| b)) w xs =
      dot (present i a) w xs + dot (present i b) w xs := by
    intro xs
    induction xs with
    | nil => simp [dot]
    | cons g gs ih =>
      simp only [dot,ih,present,Nat.testBit_or]
      have hn := ab (g%10)
      by_cases e : g / 10 = i <;> cases ha : a.testBit (g%10) <;>
        cases hb : b.testBit (g%10) <;> simp [e,ha,hb] at hn ⊢ <;> omega
  exact aux _

theorem score_mono (w : Weights) (hw : ∀ j, 0 ≤ w j)
    (i : Nat) {a b : Mask} (ab : Under a b) : scores w i a ≤ scores w i b := by
  have aux : ∀ xs, dot (present i a) w xs ≤ dot (present i b) w xs := by
    intro xs
    induction xs with
    | nil => simp [dot]
    | cons g gs ih =>
      have hn := ab (g%10)
      have nonneg := hw g
      simp only [dot,present]
      by_cases e : g / 10 = i <;> cases ha : a.testBit (g%10) <;>
        cases hb : b.testBit (g%10) <;> simp [e,ha,hb] at hn ⊢ <;> omega
  exact aux _

def Safe (u : Values) (x : Allocation) (b : Mask) : Prop :=
  ∀ i, i ∈ N → ∀ g, g ∈ items b → u i (b-g) ≤ u i (x i)

/-- A mask covered by a deletion from an old bundle. Each singleton from
    a nonsingleton has this property, by deleting any different good. -/
def Covered (x : Allocation) (a : Mask) : Prop :=
  ∃ j, j ∈ N ∧ Under a (x j) ∧ ∃ g, g ∈ items (x j) ∧ Under a (x j - g)

theorem ceiling {w : Weights} {x : Allocation} (hw : ∀ j, 0 ≤ w j)
    (ef : EFX (scores w) x) {a : Mask} (ha : Covered x a) (i) (hi : i ∈ N) :
    scores w i a ≤ scores w i (x i) := by
  obtain ⟨j,hj,sub,g,hg,rest⟩ := ha
  by_cases eq : i = j
  · subst j; exact score_mono w hw i sub
  · exact Int.le_trans (score_mono w hw i rest) (ef i hi j hj eq g hg)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem pair_table :
    goods.all (fun a => goods.all (fun b => a == b ||
      (items (a ||| b)).all (fun g => (a ||| b)-g == a || (a ||| b)-g == b))) = true := by
  decide

theorem safe_pair {w : Weights} {x : Allocation} (hw : ∀ j, 0 ≤ w j)
    (ef : EFX (scores w) x) {a b : Mask} (ha : a ∈ goods) (hb : b ∈ goods)
    (hne : a ≠ b) (hi : Covered x a) (hj : Covered x b) :
    Safe (scores w) x (a ||| b) := by
  intro i h g hg
  have tab := List.all_eq_true.mp (List.all_eq_true.mp pair_table a ha) b hb
  have tr := (eitherB tab).resolve_left (by simpa using hne)
  rcases eitherB (List.all_eq_true.mp tr g hg) with eq|eq
  · rw [(beq_iff_eq _ _).mp eq]; exact ceiling hw ef hi i h
  · rw [(beq_iff_eq _ _).mp eq]; exact ceiling hw ef hj i h

theorem safe_floor {u : Values} {x y : Allocation}
    (floors : ∀ i, i ∈ N → u i (x i) ≤ u i (y i))
    (safe : ∀ j, j ∈ N → Safe u x (y j)) : EFX u y := by
  intro i hi j hj _ g hg
  exact Int.le_trans (safe j hj i hi g hg) (floors i hi)

/-- Unchanged rows or strict gains with at least one gain and only safe
    parcels suffice for every priority order. -/
theorem pareto {u : Values} {x y : Allocation} {π : List Nat}
    (ho : ∀ i, i ∈ π ↔ i ∈ N) (hy : legal y = true)
    (safe : ∀ j, j ∈ N → Safe u x (y j))
    (gains : ∀ i, i ∈ N → x i = y i ∨ u i (x i) < u i (y i))
    (someGain : ∃ i, i ∈ N ∧ u i (x i) < u i (y i)) : Advance u π x y := by
  have le : ∀ i, i ∈ N → u i (x i) ≤ u i (y i) := by
    intro i hi
    rcases gains i hi with eq|lt
    · rw [eq]; exact Int.le_refl _
    · omega
  refine ⟨hy,safe_floor le safe,.inr ?_⟩
  obtain ⟨j,hj,lt⟩ := someGain
  have ne : x j ≠ y j := by intro h; rw [h] at lt; omega
  have hm : j ∈ π.filter (change x y) :=
    List.mem_filter.mpr ⟨(ho _).mpr hj,by simp [change,ne]⟩
  cases e : π.filter (change x y) with
  | nil => simp [e] at hm
  | cons i is =>
    have h : i ∈ π.filter (change x y) := by simp [e]
    obtain ⟨hi,changed⟩ := List.mem_filter.mp h
    refine ⟨i,by simp [e],?_⟩
    exact (gains i ((ho i).mp hi)).resolve_left (by simpa [change] using changed)

#print axioms safe_pair
#print axioms pareto
end Ten.Exchange
