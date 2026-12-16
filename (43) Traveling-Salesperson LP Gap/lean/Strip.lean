import Std

/-!
A kernel-checked part of the strip lifting argument.
Scale total mass to 3*w and redistribute a gap mass q to each of h positions.
Theorems here handle the numerical allocation for all h, and the parity test
at a vertex pair. Connectivity and the construction of the probability law
on the full graph remain mathematical arguments.
-/
namespace Strip

/-- Tracks of odd external degrees in the two modes. -/
def track (single right : Bool) : Bool × Bool :=
  if single then (!right, right) else (right, right)

/-- If a bit changes we put one copy of the rung. Otherwise we put two. -/
def rung (left right : Bool) : Nat := if left = right then 2 else 1

def evenPair (single a b : Bool) : Prop :=
  let u := track single a
  let v := track single b
  (u.1.toNat + v.1.toNat + rung a b) % 2 = 0 ∧
  (u.2.toNat + v.2.toNat + rung a b) % 2 = 0

instance (single a b : Bool) : Decidable (evenPair single a b) := by
  unfold evenPair
  infer_instance

theorem parity : ∀ single a b, evenPair single a b := by
  decide +kernel

/-- A left and a right request never reserve the same column.
Indices in both ordered lists start at 1. -/
theorem separated {h i j : Nat} (left : i ≤ (h+1)/2) (right : j ≤ (h+1)/2) :
    i < (h + 2) - j := by
  omega

/-- If a segment of a given parity is the i-th shortest, its end reservation fits. -/
theorem fits {i l : Nat} (hl : l = 2*i ∨ l+1 = 2*i) : i ≤ l := by
  omega

/-- Overlarge gap mass for h=2 can be moved to intact double rows. -/
theorem capGaps {p t g w : Nat} (total : p + t + g = 3*w) (excess : g > 2*w) :
    p + (t + (g - 2*w)) + 2*w = 3*w ∧
    p + 2*(t + (g - 2*w)) + 2*w ≤ 4*w := by
  omega

/-- h steps, p singles, t intact doubles and q gaps in each position.
The assumption q ≤ w follows from total for h ≥ 3. At h=2 use capGaps.
The returned numbers a,b are alpha and twice beta, in mass units. -/
theorem allocate {h p t q w : Nat}
    (length : 2 ≤ h) (total : p + t + h*q = 3*w)
    (path : p + 2*t + 2*((h-1)*q) ≤ 4*w) (cap : q ≤ w) :
    ∃ a b : Nat, 2*a + b = p ∧
      a + q ≤ w ∧
      a + b + t + (h-1)*q ≤ 2*w ∧
      (h = 2 → b + t ≤ w) ∧
      (3 ≤ h → b + t + (h-1)*q ≤ (h-1)*w) := by
  have mass : h*q = (h-1)*q + q := by
    rw [← Nat.succ_mul]
    have he : (h-1).succ = h := by omega
    rw [he]
  refine ⟨w-q, p-2*(w-q), ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · intro he
    subst h
    simp only [Nat.reduceSub, Nat.one_mul] at *
    omega
  · intro he
    have bound := Nat.mul_le_mul_right w (show 2 ≤ h-1 by omega)
    omega

theorem gapCap {h p t q w : Nat} (length : 3 ≤ h)
    (total : p + t + h*q = 3*w) : q ≤ w := by
  have prod := Nat.mul_le_mul_right q length
  omega

/-- Averaging the mismatch mass on a d-column split envelope arm. -/
theorem envelope {d s v : Nat} (hd : 2 ≤ d) (mismatch : d*v ≤ 4*s) :
    v ≤ 2*s := by
  have prod := Nat.mul_le_mul_right v hd
  omega

#print axioms parity
#print axioms separated
#print axioms fits
#print axioms capGaps
#print axioms allocate
#print axioms gapCap
#print axioms envelope
end Strip
