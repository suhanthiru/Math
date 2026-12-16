/- A proof for all nonnegative integer distances. In particular, a common
   list of bits can be removed from an integral Hamming contraction.
   There is no hypothesis about the existence of fixed points off the pins.
   No imports beyond Init. -/
namespace Cancellation

theorem minimum (d : Nat → Nat) : ∃ n, ∀ i, d n ≤ d i := by
  have go (k : Nat) : (∃ j, d j ≤ k) → ∃ n, ∀ i, d n ≤ d i := by
    induction k with
    | zero =>
      rintro ⟨j,h⟩
      exact ⟨j, fun i => by omega⟩
    | succ k ih =>
      rintro ⟨j,h⟩
      by_cases e : ∃ i, d i ≤ k
      · exact ih e
      · refine ⟨j, fun i => ?_⟩
        have l : ¬ d i ≤ k := fun z => e ⟨i,z⟩
        omega
  exact go (d 0) ⟨0,Nat.le_refl _⟩

variable {X Y Z P : Type}
def state (t : Z → Z) (z : Z) : Nat → Z
  | 0 => z
  | n+1 => t (state t z n)

def stable (f : Z → Y) (t : Z → Z) (a : Y) : Prop :=
  ∃ z, ∀ k, f (state t z k) = a

theorem settles (d : Y → Y → Nat) (D : Z → Z → Nat) (f : Z → Y) (t : Z → Z)
    (sep : ∀ a b, d a b = 0 → a = b)
    (contract : ∀ z w, d (f z) (f w) + D (t z) (t w) ≤ D z w) (z : Z) :
    ∃ a, stable f t a := by
  obtain ⟨j,hj⟩ := minimum (fun j => D (state t z j) (t (state t z j)))
  let w := state t z j
  have shift : ∀ i, state t w i = state t z (j+i) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      change t (state t w i) = t (state t z (j+i))
      rw [ih]
  have low : ∀ k, D w (t w) ≤ D (state t w k) (t (state t w k)) := by
    intro k
    rw [shift]
    exact hj (j+k)
  refine ⟨f w,w,fun k => ?_⟩
  suffices D (state t w k) (t (state t w k)) = D w (t w) ∧
      f (state t w k) = f w from this.2
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have b := low (k+1)
    have c := contract (state t w k) (t (state t w k))
    change D w (t w) ≤ D (t (state t w k)) (t (t (state t w k))) at b
    have e := ih.1
    have z0 : d (f (state t w k)) (f (t (state t w k))) = 0 := by omega
    change D (t (state t w k)) (t (t (state t w k))) = D w (t w) ∧
      f (t (state t w k)) = f w
    exact ⟨by omega,(sep _ _ z0).symm.trans ih.2⟩

theorem compare (d : Y → Y → Nat) (D : Z → Z → Nat) (f g : Z → Y) (t u : Z → Z)
    {r : Nat} {a b : Y} (c : ∀ z w, d (f z) (g w) + D (t z) (u w) ≤ r + D z w)
    (sa : stable f t a) (sb : stable g u b) : d a b ≤ r := by
  obtain ⟨z,hz⟩ := sa
  obtain ⟨w,hw⟩ := sb
  obtain ⟨j,hj⟩ := minimum (fun j => D (state t z j) (state u w j))
  have h := hj (j+1)
  change D (state t z j) (state u w j) ≤ D (t (state t z j)) (u (state u w j)) at h
  have l := c (state t z j) (state u w j)
  rw [hz,hw] at l
  omega

theorem cancel (delta : X → X → Nat) (d : Y → Y → Nat) (D : Z → Z → Nat)
    (diag : ∀ x, delta x x = 0) (sep : ∀ a b, d a b = 0 → a = b)
    (f : X → Z → Y) (t : X → Z → Z)
    (c : ∀ x y z w, d (f x z) (f y w) + D (t x z) (t y w) ≤ delta x y + D z w)
    (z0 : Z) (xp : P → X) (yp : P → Y) (zp : P → Z)
    (pins : ∀ i, f (xp i) (zp i) = yp i ∧ t (xp i) (zp i) = zp i) :
    ∃ F : X → Y, (∀ x y, d (F x) (F y) ≤ delta x y) ∧ (∀ i, F (xp i) = yp i) := by
  have ex : ∀ x, ∃ a, stable (f x) (t x) a := by
    intro x
    apply settles d D _ _ sep _ z0
    intro z w
    have h := c x x z w
    rwa [diag,Nat.zero_add] at h
  refine ⟨fun x => Classical.choose (ex x),?_,?_⟩
  · intro x y
    exact compare d D _ _ _ _ (c x y) (Classical.choose_spec (ex x)) (Classical.choose_spec (ex y))
  · intro i
    have he : stable (f (xp i)) (t (xp i)) (yp i) := by
      refine ⟨zp i,fun k => ?_⟩
      have fixed : state (t (xp i)) (zp i) k = zp i := by
        induction k with
        | zero => rfl
        | succ k ih =>
          change t (xp i) (state (t (xp i)) (zp i) k) = zp i
          rw [ih,(pins i).2]
      rw [fixed,(pins i).1]
    have b := compare d D _ _ _ _ (c (xp i) (xp i)) (Classical.choose_spec (ex (xp i))) he
    rw [diag] at b
    exact sep _ _ (Nat.eq_zero_of_le_zero b)
#print axioms cancel
end Cancellation
