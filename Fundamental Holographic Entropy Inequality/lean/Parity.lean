/- Standalone Lean 4.36.0. No imports beyond Init. Finite integer L1 words,
   represented by a vector over a common finite set. A weighted input bit is
   represented by 0 or its coefficient. No domain closure is assumed. -/
namespace Parity
def gap (a b : Nat) := a - b + (b - a)
def sumN {n : Nat} (x : Fin n → Nat) : Nat :=
  match n with
  | 0 => 0
  | k+1 => x 0 + sumN (n := k) (fun i => x i.succ)

def d {n : Nat} (x y : Fin n → Nat) := sumN fun i => gap (x i) (y i)
def checkBit {n m : Nat} (x : Fin n → Nat) (u : Fin m → Nat) :=
  (sumN x + sumN u) % 2

theorem d_mod {n : Nat} (x y : Fin n → Nat) :
    d x y % 2 = (sumN x + sumN y) % 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h := ih (fun i => x i.succ) (fun i => y i.succ)
    change (gap (x 0) (y 0) + d (fun i : Fin k => x i.succ) (fun i => y i.succ)) % 2 =
      ((x 0 + sumN (fun i : Fin k => x i.succ)) + (y 0 + sumN (fun i : Fin k => y i.succ))) % 2
    unfold gap
    omega

theorem add_check {n m : Nat} {x y : Fin n → Nat} {u v : Fin m → Nat}
    (h : d u v ≤ d x y) :
    d u v + gap (checkBit x u) (checkBit y v) ≤ d x y := by
  have a := d_mod x y
  have b := d_mod u v
  unfold gap checkBit
  omega

def contract {D : Type} {n m : Nat}
    (X : D → Fin n → Nat) (Y : D → Fin m → Nat) :=
  ∀ a b, d (Y a) (Y b) ≤ d (X a) (X b)

theorem append_bit {D T : Type} {n m : Nat}
    (X : D → Fin n → Nat) (Y : D → Fin m → Nat) (t : T → D)
    (L : T → Fin n → Nat) (R : T → Fin m → Nat)
    (p : ∀ i, X (t i) = L i) (q : ∀ i, Y (t i) = R i)
    (h : contract X Y) :
    ∃ c : D → Nat, (∀ a, c a ≤ 1) ∧
      (∀ i, c (t i) = (sumN (L i) + sumN (R i)) % 2) ∧
      (∀ a b, d (Y a) (Y b) + gap (c a) (c b) ≤ d (X a) (X b)) := by
  refine ⟨fun a => checkBit (X a) (Y a), ?_, ?_, ?_⟩
  · intro a
    change checkBit (X a) (Y a) ≤ 1
    unfold checkBit
    omega
  · intro i
    change checkBit (X (t i)) (Y (t i)) = _
    rw [p i, q i]
    rfl
  · exact fun a b => add_check (h a b)

theorem even_on_tight_edges {n m : Nat} {x y : Fin n → Nat} {u v : Fin m → Nat}
    (h : d x y = d u v) : checkBit x u = checkBit y v := by
  have a := add_check (x := x) (y := y) (u := u) (v := v) (Nat.le_of_eq h.symm)
  unfold gap at a
  omega

#print axioms append_bit
#print axioms even_on_tight_edges
end Parity
