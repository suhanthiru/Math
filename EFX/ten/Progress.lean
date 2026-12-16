/- Strengthening to the list of actual assignments and termination.
   These theorems need no assumptions about the discovery algorithm. -/
import Pattern
import Perturb
open Ten Ten.Semantics Ten.Pattern
namespace Ten.Progress

def Advance (u : Values) (π : List Nat) (x y : Allocation) : Prop :=
  legal y = true ∧ EFX u y ∧ (filled y = true ∨ improves u x y π)

/-- A failed bid contributes a true clause, even without global maximality. -/
theorem missed {w : Weights} {π : List Nat} {x : Allocation} {b : Bid}
    (hw : ∀ j, 0 ≤ w j) (hd : distinct (scores w))
    (hx : legal x = true) (ho : Order π) (ok : usable x b = true)
    (no : ¬ Advance (scores w) π x b.y) :
    Sat (evaluation w π) (offered x b) := by
  apply Classical.byContradiction
  intro h
  have hf := false_raw (eval_consistent w π) (eval_one w π) _ h
  have hf' : FalseAt (evaluation w π) (spread (rowTests x b) N) :=
    fun z hz => hf z (appMem.mpr (.inr hz))
  have hf'' : FalseAt (evaluation w π) (guards x b) :=
    fun z hz => hf z (appMem.mpr (.inl hz))
  have hr := eval_reflects w π hw hd
  unfold usable at ok
  have hy := (both (both ok).1).1
  have hefx := efx_sound hr hx hy hf'
  apply no
  refine ⟨hy,hefx,?_⟩
  cases hfull : filled b.y with
  | true => exact .inl rfl
  | false =>
    have gain := (both ok).2
    rw [hfull] at gain
    simp only [Bool.false_or] at gain
    obtain ⟨hc,hk⟩ := both gain
    exact .inr (priority_sound hr hd hx hy ho.1 (eval_priorities w π) hc hk hfull hf'')

/-- The actual list of moves in a verified refutation suffices. -/
theorem recorded_exchange {s : State} {w : Weights} {π : List Nat}
    (hw : ∀ j, 0 ≤ w j) (hd : distinct (scores w)) (hf : Fits s (scores w))
    (ho : Order π) (ls : List Line) (ok : checks s ls = true) :
    ∃ b, Line.bid b ∈ ls ∧ Advance (scores w) π s.old b.y := by
  apply Classical.byContradiction
  intro no
  unfold checks acceptsFile at ok
  obtain ⟨ok1,ok2⟩ := both ok
  obtain ⟨hx,good⟩ := both ok1
  apply refutation (eval_interprets w π hw hd) (eval_consistent w π) (eval_one w π) _ _ ok2
  intro step hs
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hs
  have hc := List.all_eq_true.mp good l hl
  cases l with
  | fact c =>
    exact encoded_true w π hw hd (context s) (context_sound hx hd hf ho) c (of_decide_eq_true hc)
  | bid b => exact missed hw hd hx ho hc (fun h => no ⟨b,hl,h⟩)
  | sum _ => trivial
  | infer _ _ => trivial

/-- At an unmarked shape no preferences, sources or sorting are assumed. -/
theorem preliminary_exchange {s : State} {w : Weights} {π : List Nat}
    (hw : ∀ j, 0 ≤ w j) (hd : distinct (scores w)) (ef : EFX (scores w) s.old)
    (unmarked : s.tags.size = 0) (ho : Order π) (ls : List Line) (ok : checks s ls = true) :
    ∃ b, Line.bid b ∈ ls ∧ Advance (scores w) π s.old b.y := by
  have fit : Fits s (scores w) := by
    refine ⟨ef,?_,?_,?_,?_,?_⟩
    · intro h; omega
    · intro j _ h; omega
    all_goals intro j _ h; have h' := h.1; omega
  exact recorded_exchange hw hd fit ho ls ok

/-- Maximize one row in a nonempty collection of legal partial allocations.
    The bound on bundle masks avoids any bound on the integer values. -/
theorem one_max (p : Allocation → Prop) (u : Values) (i : Nat) (hi : i ∈ N)
    (nonempty : ∃ x, p x) (ok : ∀ x, p x → legal x = true) :
    ∃ x, p x ∧ ∀ y, p y → u i (y i) ≤ u i (x i) := by
  suffices aux : ∀ n : Nat, ∃ x, p x ∧ ∀ y, p y → y i < n → u i (y i) ≤ u i (x i) by
    obtain ⟨x,hx,best⟩ := aux 1024
    exact ⟨x,hx,fun y hy => best y hy (bounded (ok y hy) i hi)⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := nonempty
    exact ⟨x,hx,by intro y _ hlt; omega⟩
  | succ n ih =>
    obtain ⟨x,hx,best⟩ := ih
    by_cases new : ∃ z, p z ∧ z i = n ∧ u i (x i) < u i (z i)
    · obtain ⟨z,hz,he,gt⟩ := new
      refine ⟨z,hz,?_⟩
      intro y hy hle
      by_cases e : y i = n
      · rw [e,he]; exact Int.le_refl _
      · have h := best y hy (by omega)
        omega
    · refine ⟨x,hx,?_⟩
      intro y hy hle
      by_cases e : y i = n
      · exact Int.not_lt.mp (fun lt => new ⟨y,hy,e,lt⟩)
      · exact best y hy (by omega)

/-- Maximize by a priority list, restricting to a maximizing physical bundle
    at each earlier row. No genericity is needed for this lemma. -/
theorem best (u : Values) (π : List Nat) (hp : ∀ i, i ∈ π → i ∈ N)
    (p : Allocation → Prop) (nonempty : ∃ x, p x) (ok : ∀ x, p x → legal x = true) :
    ∃ x, p x ∧ ∀ y, p y → ¬ improves u x y π := by
  induction π generalizing p with
  | nil =>
    obtain ⟨x,hx⟩ := nonempty
    exact ⟨x,hx,by intro y _; simp [improves]⟩
  | cons i is ih =>
    obtain ⟨m,hm,top⟩ := one_max p u i (hp i (by simp)) nonempty ok
    let q : Allocation → Prop := fun z => p z ∧ z i = m i
    obtain ⟨x,⟨hx,he⟩,last⟩ := ih (fun j hj => hp j (by simp [hj])) q
      ⟨m,hm,rfl⟩ (fun z hz => ok z hz.1)
    refine ⟨x,hx,?_⟩
    intro y hy hbetter
    by_cases eq : x i = y i
    · apply last y ⟨hy,eq.symm.trans he⟩
      simpa [improves,change,eq] using hbetter
    · obtain ⟨j,hj,gt⟩ := hbetter
      have h : i = j := by simpa [change,eq] using hj
      subst j
      rw [he] at gt
      exact Int.not_lt.mpr (top y hy) gt

/-- No infinite sequence of legal priority improvements exists. -/
theorem no_infinite (u : Values) (π : List Nat) (hp : ∀ i, i ∈ π → i ∈ N)
    (x : Nat → Allocation) (ok : ∀ n, legal (x n) = true)
    (moves : ∀ n, improves u (x n) (x (n+1)) π) : False := by
  let p : Allocation → Prop := fun y => ∃ n, y = x n
  obtain ⟨_,⟨n,rfl⟩,top⟩ := best u π hp p ⟨x 0,0,rfl⟩
    (by intro y hy; obtain ⟨k,rfl⟩ := hy; exact ok k)
  exact top _ ⟨n+1,rfl⟩ (moves n)

theorem exists_of_progress (u : Values) (π : List Nat) (hp : ∀ i, i ∈ π → i ∈ N)
    (move : ∀ x, legal x = true → EFX u x → filled x = false → ∃ y, Advance u π x y) :
    ∃ x, legal x = true ∧ filled x = true ∧ EFX u x := by
  let empty : Allocation := fun _ => 0
  have he : EFX u empty := by
    intro i _ j _ _ g hg
    have : items (empty j) = [] := by change items 0 = []; decide
    rw [this] at hg
    contradiction
  obtain ⟨x,⟨hx,hf⟩,top⟩ := best u π hp (fun x => legal x = true ∧ EFX u x)
    ⟨empty,by decide,he⟩ (fun _ h => h.1)
  cases h : filled x with
  | true => exact ⟨x,hx,h,hf⟩
  | false =>
    obtain ⟨y,hy,hey,hout⟩ := move x hx hf h
    exact ⟨y,hy,hout.resolve_right (top y ⟨hy,hey⟩),hey⟩

/-- It remains to supply one local improvement theorem on generic inputs.
    The priority list N is the fixed order 0,1,2,3. -/
theorem integer_solution
    (move : ∀ w : Weights, (∀ j, 0 ≤ w j) → distinct (scores w) →
      ∀ x, legal x = true → EFX (scores w) x → filled x = false →
        ∃ y, Advance (scores w) N x y)
    (w : Weights) (hw : ∀ j, 0 ≤ w j) :
    ∃ x, legal x = true ∧ filled x = true ∧ EFX (scores w) x := by
  apply Perturb.generic_suffices _ w hw
  intro v hv hd
  exact exists_of_progress (scores v) N (fun _ h => h) (move v hv hd)

#print axioms integer_solution
#print axioms recorded_exchange
#print axioms preliminary_exchange
#print axioms no_infinite
#print axioms exists_of_progress
end Ten.Progress
