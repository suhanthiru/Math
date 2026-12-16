/- Pure kernel proof of the interval reduction in finite nonnegative integer
   coordinates. A weighted bit of weight a is represented by 0 or a.
   Lists of identical output bits may be kept literally. No closure condition
   or graph validity theorem is assumed here. -/
namespace Interval

abbrev Word (n : Nat) := Fin n → Nat

def mass {n : Nat} (x : Word n) : Nat :=
  match n with
  | 0 => 0
  | k+1 => x 0 + mass (n := k) (fun i => x i.succ)

def gap (a b : Nat) : Nat := a-b+(b-a)
def dist {n : Nat} (x y : Word n) : Nat := mass (fun j => gap (x j) (y j))
def overlap {n : Nat} (x y : Word n) : Nat := mass (fun j => min (x j) (y j))
def sub {n : Nat} (x y : Word n) : Prop := ∀ i, x i ≤ y i

section Metric
variable {n : Nat}
theorem from_zero (x : Word n) : dist (fun _ => 0) x = mass x := by
  unfold dist gap
  simp

theorem distance (x y : Word n) :
    dist x y + 2 * overlap x y = mass x + mass y := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h := ih (fun i => x i.succ) (fun i => y i.succ)
    change gap (x 0) (y 0) + dist (n := k) (fun i => x i.succ) (fun i => y i.succ) +
      2 * (min (x 0) (y 0) + overlap (n := k) (fun i => x i.succ) (fun i => y i.succ)) =
      (x 0 + mass (n := k) (fun i => x i.succ)) + (y 0 + mass (n := k) (fun i => y i.succ))
    unfold gap
    omega

theorem lower (x y : Word n) : mass y ≤ mass x + dist x y := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have h := ih (fun i => x i.succ) (fun i => y i.succ)
    change y 0 + mass (n := k) (fun i => y i.succ) ≤
      x 0 + mass (n := k) (fun i => x i.succ) +
      (gap (x 0) (y 0) + dist (n := k) (fun i => x i.succ) (fun i => y i.succ))
    unfold gap
    omega

theorem along {x y : Word n} (h : sub x y) : mass x + dist x y = mass y := by
  have e : overlap x y = mass x := by
    unfold overlap
    have r : (fun i => min (x i) (y i)) = x := by
      funext i
      have z := h i
      change min (x i) (y i) = x i
      omega
    rw [r]
  have d := distance x y
  omega

theorem no_detour (x y : Word n) (h : mass x + dist x y ≤ mass y) : sub x y := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ k ih =>
    have b := lower (n := k) (fun i => x i.succ) (fun i => y i.succ)
    change x 0 + mass (n := k) (fun i => x i.succ) +
      (gap (x 0) (y 0) + dist (n := k) (fun i => x i.succ) (fun i => y i.succ)) ≤
      y 0 + mass (n := k) (fun i => y i.succ) at h
    unfold gap at h
    have h' := ih (fun i => x i.succ) (fun i => y i.succ) (by omega)
    intro i
    exact Fin.cases (motive := fun j => x j ≤ y j) (by omega) h' i
end Metric

section Map
variable {D : Type} {m n : Nat}
variable (x : D → Word n) (y : D → Word m)
variable (contract : ∀ i j, dist (y i) (y j) ≤ dist (x i) (x j))
variable (o a : D) (xo : x o = (fun _ => 0)) (yo : y o = (fun _ => 0))
variable (tight : mass (x a) = mass (y a))
include contract xo yo tight

theorem rank (u : D) (hu : sub (x u) (x a)) : mass (y u) = mass (x u) := by
  have e := contract o u
  rw [xo, yo, from_zero, from_zero] at e
  have l := lower (y u) (y a)
  have b := contract u a
  have c := along hu
  omega

theorem monotone (u v : D) (hu : sub (x u) (x a)) (hv : sub (x v) (x a))
    (h : sub (x u) (x v)) : sub (y u) (y v) := by
  have eu := rank x y contract o a xo yo tight u hu
  have ev := rank x y contract o a xo yo tight v hv
  have b := contract u v
  have c := along h
  exact no_detour _ _ (by omega)

theorem cover (u p : D) (hu : sub (x u) (x a)) (hp : mass (x p) = mass (y p)) :
    overlap (x u) (x p) ≤ overlap (y u) (y p) := by
  have ex := distance (x u) (x p)
  have ey := distance (y u) (y p)
  have b := contract u p
  have e := rank x y contract o a xo yo tight u hu
  omega

theorem support (u : D) (hu : sub (x u) (x a)) : sub (y u) (y a) := by
  exact monotone x y contract o a xo yo tight u a hu (fun _ => Nat.le_refl _) hu
end Map
#print axioms rank
#print axioms monotone
#print axioms support
#print axioms cover
end Interval
