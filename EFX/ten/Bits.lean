/- Exact singleton, deletion, and cardinality lemmas for the ten-bit masks. -/
import Exchange
open Ten Ten.Semantics Ten.Perturb
namespace Ten.Exchange

theorem Under.trans {a b c : Nat} (ab : Under a b) (bc : Under b c) : Under a c :=
  fun k h => bc k (ab k h)

theorem under_and {a b : Nat} : Under a b ↔ a &&& b = a := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    cases e : a.testBit k
    · simp
    · simp [h k e]
  · intro h k ha
    have hz := congrArg (fun a : Nat => a.testBit k) h
    simpa [Nat.testBit_and,ha] using hz

theorem left_under (a b : Nat) : Under a (a ||| b) :=
  fun k h => by simp [Nat.testBit_or,h]

theorem right_under (a b : Nat) : Under b (a ||| b) :=
  fun k h => by simp [Nat.testBit_or,h]

theorem Under.le {a b : Nat} (h : Under a b) (hb : b < 1024) : a ≤ b := by
  have ha : a < 1024 := by
    have r := Nat.and_lt_two_pow (n:=10) a hb
    rw [under_and.mp h] at r
    exact r
  have t := score_mono binary (fun _ => Int.ofNat_zero_le _) 0 h
  rw [bin_eq 0 _ (by simp [N]) ha,bin_eq 0 _ (by simp [N]) hb] at t
  exact Int.ofNat_le.mp t

theorem or_sum {a b : Nat} (ha : a < 1024) (hb : b < 1024) (h : Apart a b) :
    a ||| b = a + b := by
  have hu : a ||| b < 1024 := Nat.or_lt_two_pow (n:=10) ha hb
  have t := score_add binary 0 h
  have m : 0 ∈ N := by simp [N]
  rw [bin_eq _ _ m hu, bin_eq _ _ m ha, bin_eq _ _ m hb] at t
  exact Int.ofNat_inj.mp t

theorem powbit (n g : Nat) : (2^n : Nat).testBit g = decide (g = n) := by
  have h := Nat.testBit_mul_pow_two (i:=n) (a:=1) (j:=g)
  rw [Nat.mul_one] at h
  rw [h]
  cases e : g-n with
  | zero =>
    have hg : g ≥ n ↔ g = n := by omega
    simp [hg]
  | succ r =>
    have hn : g ≠ n := by omega
    simp [Nat.testBit_succ,hn]

def hit (b h : Nat) : Bool := (b &&& h) != 0

theorem bit_hit (a n : Nat) : hit a (2^n) = a.testBit n := by
  unfold hit
  cases e : a.testBit n with
  | false =>
    have eq : a &&& (2^n) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro g
      by_cases eg : g = n
      · simp [Nat.testBit_and,eg,e]
      · simp [Nat.testBit_and,powbit,eg]
    simp [eq]
  | true =>
    have ne : a &&& (2^n) ≠ 0 := by
      intro h
      have hz := congrArg (fun a : Nat => a.testBit n) h
      simp [Nat.testBit_and,powbit,e] at hz
    simp [ne]

theorem bit_under (a n : Nat) : Under (2^n) a ↔ a.testBit n = true := by
  constructor
  · intro h; exact h n (by simp [powbit])
  · intro h k hk
    have e : k = n := by simpa [powbit] using hk
    rw [e]; exact h

theorem singleton {g : Nat} (h : g ∈ goods) : ∃ n : Nat, g = 2^n := by
  obtain ⟨n,_,e⟩ := List.mem_map.mp h
  exact ⟨n,e.symm⟩

theorem item_iff {a g : Nat} : g ∈ items a ↔ g ∈ goods ∧ Under g a := by
  change g ∈ goods.filter (hit a) ↔ _
  rw [List.mem_filter]
  constructor
  · rintro ⟨hg,he⟩
    obtain ⟨n,rfl⟩ := singleton hg
    rw [bit_hit] at he
    exact ⟨hg,(bit_under _ _).mpr he⟩
  · rintro ⟨hg,hu⟩
    obtain ⟨n,rfl⟩ := singleton hg
    exact ⟨hg,by rw [bit_hit]; exact (bit_under _ _).mp hu⟩

theorem one_info {g : Nat} (h : g ∈ goods) : 0 < g ∧ g < 1024 ∧ pop g = 1 := by
  have table : goods.all (fun h => decide (0 < h ∧ h < 1024 ∧ pop h = 1)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp table g h)

theorem pop_add {a b : Nat} (h : Apart a b) : pop (a ||| b) = pop a + pop b := by
  suffices aux : ∀ xs : List Nat, (∀ g, g ∈ xs → g ∈ goods) →
      (xs.filter (hit (a ||| b))).length =
      (xs.filter (hit a)).length + (xs.filter (hit b)).length by
    exact aux goods (fun _ hg => hg)
  intro xs
  induction xs with
  | nil => simp
  | cons g gs ih =>
    intro hg
    obtain ⟨n,rfl⟩ := singleton (hg g (by simp))
    have ht := ih (fun t hm => hg t (by simp [hm]))
    have hn := h n
    simp only [List.filter_cons,bit_hit,Nat.testBit_or]
    cases ha : a.testBit n <;> cases hb : b.testBit n <;>
      simp only [ha,hb,Bool.or_true,Bool.true_or,Bool.or_false,Bool.false_eq_true,
        if_false,if_true,List.length_cons] at hn ⊢ <;> first | omega | exact False.elim (hn trivial trivial)

theorem delete_split {a g : Nat} (ha : a < 1024) (hg : g ∈ items a) :
    Under (a-g) a ∧ Apart (a-g) g ∧ (a-g) ||| g = a ∧ pop a = pop (a-g)+1 := by
  obtain ⟨hs,hu⟩ := item_iff.mp hg
  obtain ⟨_,hb,hp⟩ := one_info hs
  let r := a ^^^ g
  have hr : r < 1024 := Nat.xor_lt_two_pow (n:=10) ha hb
  have ap : Apart r g := by
    intro k hk ht
    simp [r,Nat.testBit_xor,ht,hu k ht] at hk
  have eq : r ||| g = a := by
    apply Nat.eq_of_testBit_eq
    intro k
    cases e : g.testBit k with
    | true => simp [r,Nat.testBit_xor,e,hu k e]
    | false => simp [r,Nat.testBit_xor,e]
  have ho := or_sum hr hb ap
  have he : a-g = r := by
    rw [← eq,ho,Nat.add_sub_cancel]
  rw [he]
  have hsub := left_under r g
  rw [eq] at hsub
  have hpop := pop_add ap
  rw [eq,hp] at hpop
  exact ⟨hsub,ap,eq,hpop⟩

theorem last_apart (a : Nat) (ha : a < 512) : Apart 512 a := by
  intro k hk h
  have ek : k = 9 := by
    change (2^9 : Nat).testBit k = true at hk
    simpa only [powbit,decide_eq_true_eq] using hk
  subst k
  rw [Nat.testBit_lt_two_pow (i:=9) ha] at h
  contradiction

theorem last_sum (a : Nat) (ha : a < 512) : 512 ||| a = 512+a :=
  or_sum (by decide) (Nat.lt_trans ha (by decide)) (last_apart a ha)

theorem old_safe {w : Weights} {x : Allocation} (hw : ∀ g, 0 ≤ w g)
    (hx : legal x = true) (ef : EFX (scores w) x) (j : Nat) (hj : j ∈ N) :
    Safe (scores w) x (x j) := by
  intro i hi g hg
  by_cases e : i = j
  · subst i
    exact score_mono w hw _ (delete_split (bounded hx j hj) hg).1
  · exact ef i hi j hj e g hg

#print axioms delete_split
#print axioms old_safe
end Ten.Exchange
