/- The exact metric reduction used by the positive certificate.
   Columns are ordered so that no later support is contained in an earlier
   one. A compatible word agrees with terminal rows on every pair of columns.
   We prove contraction for all pairs from contraction on induced edges,
   allowing an arbitrary natural-number multiplier. Finally we instantiate
   the theorem with the 27 weighted columns of the eight-party example. -/
import T8

namespace Compatible
open Interval
variable {n m : Nat}

theorem reflected (x y : Word n) : dist x y = dist y x := by
  unfold dist
  apply congrArg mass
  funext i
  unfold gap
  omega

theorem self (x : Word n) : dist x x = 0 := by
  have a := along (x := x) (y := x) (fun i => Nat.le_refl _)
  omega

theorem eq_zero (x y : Word n) (h : dist x y = 0) : x = y := by
  have h' := reflected x y
  have a := lower x y
  have b := lower y x
  have c := no_detour x y (by omega)
  have d := no_detour y x (by omega)
  exact funext fun i => Nat.le_antisymm (c i) (d i)

theorem triangle (x y z : Word n) :
    dist x z ≤ dist x y + dist y z := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have e := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)
    change gap (x 0) (z 0) + dist (n := k) (fun i => x i.succ) (fun i => z i.succ)
      ≤ gap (x 0) (y 0) + dist (n := k) (fun i => x i.succ) (fun i => y i.succ) +
        (gap (y 0) (z 0) + dist (n := k) (fun i => y i.succ) (fun i => z i.succ))
    unfold gap
    omega

theorem split (x y z : Word n) (h : ∀ i, z i = x i ∨ z i = y i) :
    dist x z + dist z y = dist x y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have e := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ)
      (fun i => h i.succ)
    change gap (x 0) (z 0) + dist (n := k) (fun i => x i.succ) (fun i => z i.succ) +
      (gap (z 0) (y 0) + dist (n := k) (fun i => z i.succ) (fun i => y i.succ)) =
      gap (x 0) (y 0) + dist (n := k) (fun i => x i.succ) (fun i => y i.succ)
    have f := h 0
    unfold gap
    omega

theorem least (p : Fin n → Prop) (i : Fin n) (h : p i) :
    ∃ j, p j ∧ ∀ k, p k → j.val ≤ k.val := by
  by_cases b : ∃ j, p j ∧ j.val < i.val
  · obtain ⟨j,hj,hji⟩ := b
    exact least p j hj
  · refine ⟨i,h,fun j hj => ?_⟩
    exact Nat.le_of_not_gt (fun hj' => b ⟨j,hj,hj'⟩)
termination_by i.val

variable {T : Type}
abbrev legal (p : T → Word n) (x : Word n) :=
  ∀ i j, ∃ t, x i = p t i ∧ x j = p t j
abbrev Dom (p : T → Word n) := {x : Word n // legal p x}

def edge (x y : Word n) := ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j

structure Columns (p : T → Word n) : Prop where
  zero : ∃ t, ∀ i, p t i = 0
  bit : ∀ t u i, p t i ≠ 0 → p u i ≠ 0 → p t i = p u i
  order : ∀ i j, i.val < j.val → ∃ t, p t i = 0 ∧ p t j ≠ 0

variable {p : T → Word n}

theorem Columns.agree (c : Columns p) (x y : Dom p) (i : Fin n)
    (h : x.val i ≠ 0) (h' : y.val i ≠ 0) : x.val i = y.val i := by
  obtain ⟨t,e,_⟩ := x.property i i
  obtain ⟨u,f,_⟩ := y.property i i
  rw [e,f]
  exact c.bit t u i (e ▸ h) (f ▸ h')

/-- Remove a least-index excess bit. Every remaining positive column either
    occurs in the target or has a later index. Both cases give a terminal
    witnessing compatibility with the newly cleared column. -/
theorem Columns.drop (c : Columns p) (x y : Dom p)
    (h : ∃ i, x.val i ≠ 0 ∧ y.val i = 0) :
    ∃ z : Dom p, edge x.val z.val ∧
      dist x.val z.val + dist z.val y.val = dist x.val y.val := by
  obtain ⟨i₀,hi₀⟩ := h
  obtain ⟨i,⟨hx,hy⟩,lo⟩ :=
    least (fun i => x.val i ≠ 0 ∧ y.val i = 0) i₀ hi₀
  let z : Word n := fun j => if j = i then 0 else x.val j
  have zi : z i = 0 := by simp [z]
  have rest : ∀ j, j ≠ i → z j = x.val j := by
    intro j hj
    simp [z,hj]
  have pair : ∀ j, ∃ t, z i = p t i ∧ z j = p t j := by
    intro j
    by_cases hj : z j = 0
    · obtain ⟨t,ht⟩ := c.zero
      exact ⟨t,zi.trans (ht i).symm,hj.trans (ht j).symm⟩
    have neq : j ≠ i := by intro e; subst j; exact hj zi
    have pos : x.val j ≠ 0 := fun e => hj ((rest j neq).trans e)
    by_cases h' : y.val j = 0
    · have hij := lo j ⟨pos,h'⟩
      obtain ⟨t,ti,tj⟩ := c.order i j (by omega)
      obtain ⟨u,uj,_⟩ := x.property j j
      have val := c.bit u t j (uj ▸ pos) tj
      exact ⟨t,zi.trans ti.symm,(rest j neq).trans (uj.trans val)⟩
    · obtain ⟨t,ti,tj⟩ := y.property i j
      exact ⟨t,zi.trans (hy.symm.trans ti),
        (rest j neq).trans ((c.agree x y j pos h').trans tj)⟩
  have hz : legal p z := by
    intro a b
    by_cases ha : a = i
    · subst a; exact pair b
    by_cases hb : b = i
    · subst b
      obtain ⟨t,ti,ta⟩ := pair a
      exact ⟨t,ta,ti⟩
    rw [rest a ha,rest b hb]
    exact x.property a b
  refine ⟨⟨z,hz⟩, ⟨i, ?_, fun j hj => (rest j hj).symm⟩, ?_⟩
  · exact fun e => hx (e.trans zi)
  · apply split
    intro j
    by_cases hji : j = i
    · subst j; exact Or.inr (zi.trans hy.symm)
    · exact Or.inl (rest j hji)

/-- This is the edge-to-ambient implication, including unequal weights. -/
theorem edges_suffice (c : Columns p) (k : Nat) (f : Dom p → Word m)
    (hedge : ∀ x y : Dom p, edge x.val y.val →
      dist (f x) (f y) ≤ k * dist x.val y.val)
    (x y : Dom p) : dist (f x) (f y) ≤ k * dist x.val y.val := by
  generalize he : dist x.val y.val = d
  induction d using Nat.strongRecOn generalizing x y with
  | ind d ih =>
    have step : ∀ a b : Dom p, dist a.val b.val = d →
        (∃ i, a.val i ≠ 0 ∧ b.val i = 0) → dist (f a) (f b) ≤ k * d := by
      intro a b e h
      obtain ⟨z,g,t⟩ := c.drop a b h
      have nz : dist a.val z.val ≠ 0 := by
        intro ha
        obtain ⟨i,hi,_⟩ := g
        exact hi (congrFun (eq_zero _ _ ha) i)
      have h' := ih (dist z.val b.val) (by omega) z b rfl
      have h'' := Nat.add_le_add (hedge a z g) h'
      rw [← Nat.mul_add,t,e] at h''
      exact Nat.le_trans (triangle _ _ _) h''
    by_cases h : ∃ i, x.val i ≠ 0 ∧ y.val i = 0
    · exact step x y he h
    by_cases h' : ∃ i, y.val i ≠ 0 ∧ x.val i = 0
    · rw [reflected (f x) (f y)]
      exact step y x ((reflected _ _).trans he) h'
    have same : x = y := by
      apply Subtype.ext
      funext i
      by_cases a : x.val i = 0
      · by_cases b : y.val i = 0
        · exact a.trans b.symm
        · exact False.elim (h' ⟨i,b,a⟩)
      · exact c.agree x y i a (fun b => h ⟨i,a,b⟩)
    rw [same,self]
    exact Nat.zero_le _

#print axioms edges_suffice
end Compatible

namespace T8
open Interval Compatible

set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

theorem orderedLeft : Columns p := by
  constructor
  · exact ⟨8, by decide⟩
  · intro t u i
    simp only [p]
    split <;> split <;> simp
  · decide

/-- The map test for the doubled certificate, using the actual T8 inputs. -/
theorem doubled_edges_suffice (f : domain → Word 100)
    (h : ∀ x y : domain, edge x.val y.val →
       dist (f x) (f y) ≤ 2 * dist x.val y.val) (x y : domain) :
       dist (f x) (f y) ≤ 2 * dist x.val y.val :=
  edges_suffice orderedLeft 2 f h x y

#print axioms doubled_edges_suffice
end T8
