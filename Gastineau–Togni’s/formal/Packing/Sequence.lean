import Packing.Dense

/-!
A semantic interface to the prefix recursion. Positions start at 0 and
the positive symbols are one-based labels on the second polygon.
-/
namespace Packing.Dense

structure Sequence (n m : Nat) (p : Nat → Nat) : Prop where
  size : 5 ≤ n
  start : p 0 = 1
  period : ∀ i, p (n+i) = p i
  bound : ∀ i, p i ≤ m
  unique : ∀ i j, i < n → j < n → p i ≠ 0 → p i = p j → i = j
  joins : ∀ i, allowed m (p (i+1)) (p i) = true
  window : ∀ i, blocked m (p (i+3)) (p (i+2)) (p (i+1)) (p i) = true
  dense : ∀ j, j < m → ∃ i, i < n ∧ (p i = j+1 ∨ p i = ((j+1)%m)+1)

def back (p : Nat → Nat) (l : Nat) := ((List.range l).map p).reverse
theorem back_succ (p : Nat → Nat) (l : Nat) : back p (l+1) = p l :: back p l := by
  simp [back,List.range_succ]
theorem back_three (p : Nat → Nat) (l : Nat) (hl : 3 ≤ l) :
    back p l = p (l-1) :: p (l-2) :: p (l-3) :: back p (l-3) := by
  rw [show l = (l-3)+3 by omega]
  simp only [back_succ,Nat.add_sub_cancel]
  congr 2 <;> omega

@[simp] theorem mem_back {l a : Nat} {p : Nat → Nat} :
    a ∈ back p l ↔ ∃ i, i < l ∧ p i = a := by
  simp [back]

namespace Sequence
variable {n m i : Nat} {p : Nat → Nat} (P : Sequence n m p)
include P

theorem next (hi : 0 < i) (hi' : i < n) : step m (back p i) (p i) = true := by
  have fresh : (p i == 0 || !(back p i).contains (p i)) = true := by
    by_cases z : p i = 0
    · simp [z]
    have no : p i ∉ back p i := by
      rw [mem_back]
      rintro ⟨j,hj,eq⟩
      exact (Nat.ne_of_gt hj) (P.unique i j hi' (by omega) z eq.symm)
    simp [no]
  unfold step
  simp only [fresh,Bool.true_and]
  rw [Bool.and_eq_true]
  constructor
  · obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
    rw [back_succ]
    exact P.joins _
  · by_cases small : i < 3
    · have h : i = 1 ∨ i = 2 := by omega
      rcases h with rfl|rfl <;> rfl
    obtain ⟨k,rfl⟩ : ∃ k, i = k+3 := ⟨i-3,by omega⟩
    rw [back_succ,back_succ,back_succ]
    exact P.window _

theorem last : close m (back p n) = true := by
  have hn := P.size
  have len : 3 ≤ n := by omega
  have first : ∃ t, (back p n).reverse = p 0 :: p 1 :: p 2 :: t := by
    unfold back
    rw [List.reverse_reverse]
    obtain ⟨k,eq⟩ : ∃ k, n = 3+k := ⟨n-3,by omega⟩
    rw [eq,List.range_add,List.map_append]
    exact ⟨_,rfl⟩
  have final : ((List.range m).all (fun j =>
      (back p n).contains (j+1) || (back p n).contains (((j+1)%m)+1))) = true := by
    apply List.all_eq_true.mpr
    intro j hj
    obtain ⟨i,hi,h⟩ := P.dense j (List.mem_range.mp hj)
    rw [Bool.or_eq_true,List.contains_iff_mem,List.contains_iff_mem,mem_back,mem_back]
    exact h.imp (fun eq => ⟨i,hi,eq⟩) (fun eq => ⟨i,hi,eq⟩)
  obtain ⟨t,rev⟩ := first
  have done := back_three p n len
  have z : p n = p 0 := P.period 0
  have a := P.joins (n-1)
  have b := P.window (n-3)
  have c := P.window (n-2)
  have d := P.window (n-1)
  rw [show n-1+1=n by omega,z] at a
  rw [show n-3+3=n by omega,z,show n-3+2=n-1 by omega,show n-3+1=n-2 by omega] at b
  rw [show n-2+3=n+1 by omega,P.period,show n-2+2=n by omega,z,
    show n-2+1=n-1 by omega] at c
  rw [show n-1+3=n+2 by omega,P.period,show n-1+2=n+1 by omega,P.period,
    show n-1+1=n by omega,z] at d
  unfold close
  rw [rev,done]
  rw [done] at final
  simp only [a,b,c,d,final,Bool.true_and]

theorem extend (k : Nat) (hi : 0 < i) (eq : i+k = n) :
    Extends m k (back p i) (back p n) := by
  induction k generalizing i with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    exact .done _ P.last
  | succ k ih =>
    exact .add (p i) (P.bound i) (P.next hi (by omega))
      (by rw [← back_succ]; exact ih (by omega) (by omega))

theorem accepted : Extends m (n-1) [1] ((List.range n).map p).reverse := by
  have h := P.extend (i := 1) (n-1) (by decide) (by have := P.size; omega)
  rw [show back p 1 = [p 0] by rfl,P.start] at h
  exact h

#print axioms accepted
end Sequence
end Packing.Dense
