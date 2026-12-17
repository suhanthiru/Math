/- Integer core of the eight-row separation from signed14.json.
   Clear the Gram denominator 8 and the common positive mass.
   The verification of the kernel input lies outside this file.
   Each row carries six strictly upper triangular entries and a weight. -/
import Init
namespace SignedNine
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
structure Atom where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  m : Int

def x0 : Atom := ⟨-8, -4, 4, 4, -4, 0, 617393779695⟩
def x1 : Atom := ⟨-7, -3, -3, 4, 4, 4, 2806449431040⟩
def x2 : Atom := ⟨-6, -6, 4, 4, -5, -2, 484765206912⟩
def x3 : Atom := ⟨-6, -2, 4, 4, -2, -2, 160186182240⟩
def x4 : Atom := ⟨-5, -2, 4, 4, -2, -2, 3423118298880⟩
def x5 : Atom := ⟨-4, -2, 4, 3, 3, -2, 825164879616⟩
def x6 : Atom := ⟨-3, -3, 0, 4, 4, 4, 4094031712320⟩
def x7 : Atom := ⟨-2, -2, 4, 4, -2, 4, 147144767168⟩

def tri (a b c : Int) : Int := 512 + 2*a*b*c - 8*(a*a+b*b+c*c)
def delta (r : Atom) : Int :=
  let a := r.a
  let b := r.b
  let c := r.c
  let d := r.d
  let e := r.e
  let f := r.f
  4096 - 64*(a*a+b*b+c*c+d*d+e*e+f*f) +
    16*(a*b*d+a*c*e+b*c*f+d*e*f) + (a*f-b*e-c*d)^2 - 4*b*e*c*d
def angle (t : Int) := -8 ≤ t ∧ t ≤ 4
def domain (r : Atom) :=
  0 < r.m ∧ angle r.a ∧ angle r.b ∧ angle r.c ∧
  angle r.d ∧ angle r.e ∧ angle r.f ∧
  0 ≤ tri r.a r.b r.d ∧ 0 ≤ tri r.a r.c r.e ∧
  0 ≤ tri r.b r.c r.f ∧ 0 ≤ tri r.d r.e r.f ∧ 0 ≤ delta r

instance (x : Int) : Decidable (angle x) := by unfold angle; infer_instance
instance (x : Atom) : Decidable (domain x) := by unfold domain; infer_instance
theorem check0 : domain x0 := by decide
theorem check1 : domain x1 := by decide
theorem check2 : domain x2 := by decide
theorem check3 : domain x3 := by decide
theorem check4 : domain x4 := by decide
theorem check5 : domain x5 := by decide
theorem check6 : domain x6 := by decide
theorem check7 : domain x7 := by decide

def row (r : Atom) (j : Nat) : Int :=
  let a := r.a
  let b := r.b
  let c := r.c
  let d := r.d
  let e := r.e
  let f := r.f
  2*r.m*(a^j*(b-d)*(c-e) + b^j*(a-d)*(c-f) + c^j*(a-e)*(b-f)
        + d^j*(a-b)*(e-f) + e^j*(a-c)*(d-f) + f^j*(b-c)*(d-e))

-- For h(t)=t^j this equals 8^(j+2) times the unnormalized score.
def moment (j : Nat) : Int :=
  row x0 j + row x1 j + row x2 j + row x3 j +
  row x4 j + row x5 j + row x6 j + row x7 j

theorem m0 : moment 0 = 0 := by decide
theorem m1 : moment 1 = 0 := by decide
theorem m2 : moment 2 = 0 := by decide
theorem m3 : moment 3 = 0 := by decide
theorem m4 : moment 4 = 0 := by decide
theorem m5 : moment 5 = 0 := by decide
theorem m6 : moment 6 = 0 := by decide
theorem m7 : moment 7 = 6663956835865190400 := by decide

-- All eight aggregate moments are nonnegative by the preceding checks.
-- Encode signed coefficients as differences of natural numbers. This
-- sum applies to the positive or the negative parts separately.
def combination (c : Nat → Nat) : Nat :=
  (moment 0).natAbs*c 0 + (moment 1).natAbs*c 1 + (moment 2).natAbs*c 2 +
  (moment 3).natAbs*c 3 + (moment 4).natAbs*c 4 + (moment 5).natAbs*c 5 +
  (moment 6).natAbs*c 6 + (moment 7).natAbs*c 7

theorem leading (c : Nat → Nat) :
    combination c = 6663956835865190400 * c 7 := by
  have z : (0 : Int).natAbs = 0 := by decide
  have s : (6663956835865190400 : Int).natAbs = 6663956835865190400 := by decide
  simp only [combination, m0, m1, m2, m3, m4, m5, m6, m7,
    z, s, Nat.zero_mul, Nat.zero_add]

-- Rpositive minus Rnegative is the scaled positive kernel average.
-- Coefficients absorb powers of eight and a common denominator.
theorem no_lower (c d : Nat → Nat) (Rpositive Rnegative : Nat)
    (positive : Rnegative < Rpositive) (h : c 7 = d 7) :
    ¬ Rpositive + combination c ≤ Rnegative + combination d := by
  rw [leading, leading, h]
  intro bad
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_right positive _) bad)

#print axioms check0
#print axioms check7
#print axioms leading
#print axioms no_lower
end SignedNine
