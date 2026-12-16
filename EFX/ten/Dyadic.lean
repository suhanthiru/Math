/- Exact nonnegative real inputs by binary prefixes. At precision n one
   good lies in [prefix n, prefix n + 1] / 2^n. The next binary digit
   selects a half-interval. We permit either expansion of a dyadic real. -/
import Solution
open Ten Ten.Semantics Ten.Exchange Ten.Source Ten.Rename
namespace Ten.Dyadic

structure Value where
  digits : Nat → Int
  nonnegative : ∀ n, 0 ≤ digits n
  next : ∀ n, 2 * digits n ≤ digits (n+1) ∧ digits (n+1) ≤ 2 * digits n + 1

abbrev Profile := Nat → Value
def atLevel (v : Profile) (n : Nat) : Weights := fun k => (v k).digits n

/-- Every lower bound for the left sum lies below the upper bound for
    the right sum, at each common precision. These interval enclosures
    have widths pop(mask) / 2^n in the original units. -/
def Le (v : Profile) (i a b : Nat) : Prop :=
  ∀ n, scores (atLevel v n) i a ≤ scores (atLevel v n) i b + (pop b : Int)

theorem nested (v : Profile) {i : Nat} (hi : i ∈ N) (a : Nat) (ha : a < 1024) (n : Nat) :
    2 * scores (atLevel v n) i a ≤ scores (atLevel v (n+1)) i a ∧
    scores (atLevel v (n+1)) i a ≤ 2 * scores (atLevel v n) i a + (pop a : Int) := by
  induction a using Nat.strongInductionOn with
  | ind a ih =>
    by_cases e : a = 0
    · rw [e,scores_zero,scores_zero,show pop 0 = 0 by decide]
      decide
    obtain ⟨g,hg⟩ := take_item ha e
    have hs := (item_iff.mp hg).1
    have lt : a-g < a := Nat.sub_lt (Nat.pos_of_ne_zero e) (one_info hs).1
    have recStep := ih _ lt (Nat.lt_trans lt ha)
    obtain ⟨_,ap,eq,ct⟩ := delete_split ha hg
    have l := score_add (atLevel v n) i ap
    have u := score_add (atLevel v (n+1)) i ap
    rw [eq] at l u
    rw [l,u,ct]
    obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hs
    have hj : j < 10 := by
      have ok : (List.range 10).all (fun k => decide (k < 10)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp ok j mem)
    rw [singleton_score _ _ _ hi hj,singleton_score _ _ _ hi hj]
    have next : 2 * atLevel v n (10*i+j) ≤ atLevel v (n+1) (10*i+j) ∧
        atLevel v (n+1) (10*i+j) ≤ 2 * atLevel v n (10*i+j)+1 :=
      (v (10*i+j)).next n
    omega

theorem stable (v : Profile) {i : Nat} (hi : i ∈ N)
    {a b : Nat} (ha : a < 1024) (hb : b < 1024) :
    ∃ k, ∀ n, k ≤ n → scores (atLevel v n) i a ≤ scores (atLevel v n) i b → Le v i a b := by
  by_cases good : Le v i a b
  · exact ⟨0,fun _ _ _ => good⟩
  have fail : ∃ k, scores (atLevel v k) i b + (pop b : Int) < scores (atLevel v k) i a := by
    apply Classical.byContradiction
    intro h
    exact good (fun k => Int.not_lt.mp (fun bad => h ⟨k,bad⟩))
  obtain ⟨k,bad⟩ := fail
  have persistent : ∀ n, k ≤ n →
      scores (atLevel v n) i b + (pop b : Int) < scores (atLevel v n) i a := by
    intro n hn
    induction hn with
    | refl => exact bad
    | @step m _ ih =>
      change scores (atLevel v (m+1)) i b + (pop b : Int) < scores (atLevel v (m+1)) i a
      have left := (nested v hi a ha m).1
      have right := (nested v hi b hb m).2
      omega
  refine ⟨k,?_⟩
  intro n hn cmp
  have later := persistent n hn
  exfalso; omega

/-- A finite list of eventual implications has a common starting index. -/
theorem uniform (p : Nat → Nat → Prop) (m : Nat)
    (one : ∀ i, i < m → ∃ k, ∀ n, k ≤ n → p i n) :
    ∃ k, ∀ n, k ≤ n → ∀ i, i < m → p i n := by
  induction m with
  | zero => exact ⟨0,fun _ _ i hi => False.elim ((Nat.not_lt_zero i) hi)⟩
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih (fun i h => one i (by omega))
    obtain ⟨t,ht⟩ := one m (by omega)
    refine ⟨k+t,?_⟩
    intro n hn i hi
    by_cases e : i = m
    · subst i; exact ht _ (by omega)
    · exact hk n (by omega) i (by omega)

theorem common_level (v : Profile) :
    ∃ n, ∀ i, i < 4 → ∀ a, a < 1024 → ∀ b, b < 1024 →
      scores (atLevel v n) i a ≤ scores (atLevel v n) i b → Le v i a b := by
  suffices tail : ∃ k, ∀ n, k ≤ n → ∀ i, i < 4 → ∀ a, a < 1024 → ∀ b, b < 1024 →
      scores (atLevel v n) i a ≤ scores (atLevel v n) i b → Le v i a b by
    obtain ⟨n,ok⟩ := tail
    exact ⟨n,ok n (Nat.le_refl _)⟩
  apply uniform
  intro i hi
  have mem : i ∈ N := by simp [N]; omega
  apply uniform
  intro a ha
  apply uniform
  intro b hb
  exact stable v mem ha hb

theorem four_ten_binary (docs : List File) (test : approved docs = true) (v : Profile) :
    ∃ x, legal x = true ∧ filled x = true ∧
      ∀ i, i ∈ N → ∀ j, j ∈ N → ∀ g, g ∈ items (x j) → Le v i (x j - g) (x i) := by
  obtain ⟨n,level⟩ := common_level v
  obtain ⟨x,hx,full,ef⟩ := four_ten docs test (atLevel v n) (fun j => (v j).nonnegative n)
  refine ⟨x,hx,full,?_⟩
  intro i hi j hj g hg
  have hi' : i < 4 := by simp [N] at hi; omega
  exact level i hi' _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (bounded hx _ hj)) _
    (bounded hx _ hi) (ef i hi j hj g hg)

#print axioms common_level
#print axioms four_ten_binary
end Ten.Dyadic
