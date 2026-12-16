/- Minimal preferred parcels, using the same integer scores and physical
   masks as the trace checker. The last good is free. -/
import Bits
open Ten Ten.Semantics Ten.Progress Ten.Exchange
namespace Ten.Source

variable {x : Allocation} {w : Weights} {π : List Nat}

structure Maximal (w : Weights) (x : Allocation) (π : List Nat) : Prop where
  weights : ∀ g, 0 ≤ w g
  generic : distinct (scores w)
  valid : legal x = true
  old : EFX (scores w) x
  order : ∀ i, i ∈ π ↔ i ∈ N
  stop : terminal (scores w) x π

def LastFree (x : Allocation) := ∀ j, j ∈ N → x j < 512

theorem individually (h : Maximal w x π) (j : Nat) (hj : j ∈ N)
    (b : Nat) (hb : b < 1024) (safe : Safe (scores w) x b)
    (free : ∀ i, i ∈ N → i ≠ j → Apart b (x i)) :
    scores w j b ≤ scores w j (x j) := by
  apply Int.not_lt.mp
  intro better
  let y : Allocation := fun k => if k = j then b else x k
  have legalY : legal y = true := by
    apply List.all_eq_true.mpr
    intro i hi
    apply (Bool.and_eq_true _ _).mpr
    refine ⟨decide_eq_true ?_,List.all_eq_true.mpr ?_⟩
    · simp only [y]; split
      · exact hb
      · exact bounded h.valid _ hi
    · intro k hk
      by_cases eq : i = k
      · simp [eq]
      · apply (Bool.or_eq_true _ _).mpr
        right
        apply (beq_iff_eq _ _).mpr
        apply apart_mask.mp
        simp only [y]
        split
        · rename_i e; subst i
          rw [if_neg (Ne.symm eq)]
          exact free k hk (Ne.symm eq)
        · rename_i ne
          split
          · exact (free i hi ne).symm
          · exact disjoint h.valid hi hk eq
  have s : ∀ i, i ∈ N → Safe (scores w) x (y i) := by
    intro i hi
    simp only [y]
    split
    · exact safe
    · exact old_safe h.weights h.valid h.old i hi
  have gain : ∀ i, i ∈ N → x i = y i ∨ scores w i (x i) < scores w i (y i) := by
    intro i _
    by_cases hi : i = j
    · subst i; exact .inr (by simpa [y] using better)
    · exact .inl (by simp [y,hi])
  have adv := pareto h.order legalY s gain ⟨j,hj,by simpa [y] using better⟩
  have endY := h.stop y legalY adv.2.1
  rcases adv.2.2 with full|win
  · simp [endY.1] at full
  · exact endY.2 win

theorem last_ceiling (h : Maximal w x π) (pool : LastFree x)
    (j : Nat) (hj : j ∈ N) : scores w j 512 < scores w j (x j) := by
  have safe : Safe (scores w) x 512 := by
    intro i _ g hg
    have hs : items 512 = [512] := by decide
    rw [hs] at hg
    have e : g = 512 := by simpa using hg
    rw [e,Nat.sub_self,scores_zero]
    exact scores_nonneg h.weights _ _
  have le := individually h j hj 512 (by decide) safe (fun i hi _ => last_apart _ (pool i hi))
  have hj' : x j < 512 := pool j hj
  have ne := h.generic j hj 512 (x j) (by decide) (bounded h.valid j hj) (by omega)
  omega

theorem least {α : Type} (p : α → Prop) (size : α → Nat) (has : ∃ a, p a) :
    ∃ b, p b ∧ ∀ c, p c → size b ≤ size c := by
  suffices aux : ∀ n, (∃ a, p a ∧ size a = n) → ∃ b, p b ∧ ∀ c, p c → size b ≤ size c by
    obtain ⟨a,ha⟩ := has
    exact aux (size a) ⟨a,ha,rfl⟩
  intro n
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    rintro ⟨a,ha,rfl⟩
    by_cases existsSmaller : ∃ c, p c ∧ size c < size a
    · obtain ⟨c,hc,hlt⟩ := existsSmaller
      exact ih (size c) hlt ⟨c,hc,rfl⟩
    · exact ⟨a,ha,fun c hc => Nat.le_of_not_lt (fun lt => existsSmaller ⟨c,hc,lt⟩)⟩

theorem retained {b g : Nat} (hb : b < 512) (hg : g ∈ items (512+b)) :
    g = 512 ∨ g ∈ items b := by
  obtain ⟨hs,hu⟩ := item_iff.mp hg
  obtain ⟨n,rfl⟩ := singleton hs
  rw [← last_sum b hb] at hu
  have hit := (bit_under _ _).mp hu
  rw [Nat.testBit_or] at hit
  rcases eitherB hit with h|h
  · change (2^9 : Nat).testBit n = true at h
    have e : n = 9 := by simpa only [powbit,decide_eq_true_eq] using h
    rw [e]; exact .inl rfl
  · exact .inr (item_iff.mpr ⟨hs,(bit_under _ _).mpr h⟩)

theorem partition {a b : Nat} (h : Under a b) :
    Under (b ^^^ a) b ∧ Apart (b ^^^ a) a ∧ (b ^^^ a) ||| a = b := by
  have eq : (b ^^^ a) ||| a = b := by
    apply Nat.eq_of_testBit_eq
    intro k
    cases e : a.testBit k with
    | true => simp [e,h k e]
    | false => simp [e]
  have sub := left_under (b ^^^ a) a
  rw [eq] at sub
  exact ⟨sub,fun k hk ht => by simp [ht,h k ht] at hk,eq⟩

theorem positive_pop {a : Nat} (ha : a < 1024) (ne : a ≠ 0) : 0 < pop a := by
  have h : a ≥ 2^0 := by omega
  obtain ⟨i,_,hi⟩ := Nat.ge_two_pow_implies_high_bit_true h
  have hlt : i < 10 := by
    apply Nat.lt_of_not_ge
    intro e
    have le : 1024 ≤ a :=
      Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1 < 2) e) (Nat.testBit_implies_ge hi)
    omega
  have hm : i ∈ List.range 10 := by
    change i ∈ [0,1,2,3,4,5,6,7,8,9]
    simp only [List.mem_cons,List.not_mem_nil]; omega
  have mem : 2^i ∈ items a := item_iff.mpr
    ⟨List.mem_map.mpr ⟨i,hm,rfl⟩,(bit_under _ _).mpr hi⟩
  obtain ⟨k,_⟩ := List.mem_iff_get.mp mem
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt

def Quiet (u : Values) (x : Allocation) (j : Nat) : Prop :=
  ∀ i, i ∈ N → u i (x j) ≤ u i (x i)

def LeastAt (u : Values) (x : Allocation) (j r : Nat) : Prop :=
  ∀ b : Nat, Under b (x j) → pop b < pop r →
    ∀ i, i ∈ N → u i (512+b) ≤ u i (x i)

theorem minimal_safe (h : Maximal w x π) (pool : LastFree x) {j r : Nat} (hj : j ∈ N)
    (quiet : Quiet (scores w) x j) (part : Under r (x j))
    (small : LeastAt (scores w) x j r) :
    Safe (scores w) x (512+r) := by
  intro i hi g hg
  have hr : r < 512 := Nat.lt_of_le_of_lt (part.le (bounded h.valid j hj)) (pool j hj)
  rcases retained hr hg with eq|mem
  · rw [eq,Nat.add_sub_cancel_left]
    exact Int.le_trans (score_mono w h.weights i part) (quiet i hi)
  · obtain ⟨sub,_,_,card⟩ := delete_split (Nat.lt_trans hr (by decide)) mem
    have le : g ≤ r := (item_iff.mp mem).2.le (Nat.lt_trans hr (by decide))
    rw [Nat.add_sub_assoc le]
    exact small (r-g) (sub.trans part) (by omega) i hi

structure Claim (u : Values) (x : Allocation) (j i r : Nat) : Prop where
  agent : i ∈ N
  other : i ≠ j
  part : Under r (x j)
  size : 0 < pop r ∧ pop r < pop (x j)
  wins : u i (x i) < u i (512+r)
  least : LeastAt u x j r
  safe : Safe u x (512+r)
  loss : u j (512+r) < u j (x j)
  price : u j 512 < u j (x j ^^^ r)

theorem claim (h : Maximal w x π) (pool : LastFree x)
    (j : Nat) (hj : j ∈ N) (quiet : Quiet (scores w) x j) :
    ∃ i r, Claim (scores w) x j i r := by
  let pref (r : Nat) := Under r (x j) ∧ ∃ i, i ∈ N ∧ scores w i (x i) < scores w i (512+r)
  have bound : x j < 512 := pool j hj
  have whole : scores w j (x j) < scores w j (512+x j) := by
    have sub := right_under 512 (x j)
    rw [last_sum _ bound] at sub
    have le := score_mono w h.weights j sub
    have ne := h.generic j hj (x j) (512+x j) (bounded h.valid j hj) (by omega) (by omega)
    omega
  have yes : ∃ r, pref r := ⟨x j,Under.refl _,j,hj,whole⟩
  obtain ⟨r,⟨sub,i,hi,win⟩,min⟩ := least pref pop yes
  have hr : r < 512 := Nat.lt_of_le_of_lt (sub.le (bounded h.valid j hj)) bound
  have small : LeastAt (scores w) x j r := by
    intro b hb lt k hk
    exact Int.not_lt.mp (fun hit => Nat.not_le.mpr lt (min b ⟨hb,k,hk,hit⟩))
  have safe := minimal_safe h pool hj quiet sub small
  have loss : scores w j (512+r) < scores w j (x j) := by
    have localOK : ∀ a, a ∈ N → a ≠ j → Apart (512+r) (x a) := by
      intro a ha ne
      rw [← last_sum _ hr]
      intro g hg hx
      rw [Nat.testBit_or] at hg
      rcases eitherB hg with label|base
      · exact last_apart _ (pool a ha) g label hx
      · exact disjoint h.valid hj ha ne.symm g (sub g base) hx
    have le := individually h j hj (512+r) (by omega) safe localOK
    have ne := h.generic j hj (512+r) (x j) (by omega) (bounded h.valid j hj) (by omega)
    omega
  have diff : i ≠ j := by intro e; subst i; omega
  have notnil : r ≠ 0 := by
    intro er; subst r
    have fail := last_ceiling h pool i hi
    rw [Nat.add_zero] at win
    omega
  obtain ⟨inX,no,eq⟩ := partition sub
  have price : scores w j 512 < scores w j (x j ^^^ r) := by
    have one := score_add w j (last_apart _ hr)
    have two := score_add w j no
    rw [last_sum _ hr] at one
    rw [eq] at two
    omega
  have rem : x j ^^^ r ≠ 0 := by
    intro e
    rw [e,scores_zero] at price
    have pos : 0 ≤ scores w j 512 := scores_nonneg h.weights j 512
    omega
  have rest := positive_pop (Nat.lt_of_le_of_lt (inX.le (bounded h.valid j hj))
    (bounded h.valid j hj)) rem
  have count := pop_add no
  rw [eq] at count
  exact ⟨i,r,hi,diff,sub,⟨positive_pop (Nat.lt_trans hr (by decide)) notnil,by omega⟩,
    win,small,safe,loss,price⟩

#print axioms claim
#print axioms last_ceiling
end Ten.Source
