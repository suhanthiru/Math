import Init

/-!
All four-slot price comparisons for the sharp pair-cover inequality.
Positions 0,1,2,3 have nonincreasing positive G-degrees. The four
variables a,b,c,d stand for half the reciprocal degrees in order.
We use no restriction on H apart from forbidding all four faces at once.
-/
namespace Tetrahedron.Ordered

def bit (m i : Nat) := (m / 2^i) % 2

/-- Multiplicity when a missing face contains a matched pair. -/
def miss (h k : Nat) := if h=0 then 3-k else 0

/-- A face with three marked pairs asks for the prices on slots
joined to the outside vertex. p,q,r are their three adjacencies
ordered by degree. H is the status of the face opposite the high slot.
The actual prices satisfy u ≤ min(2a,b), v ≤ a.
-/
def face (h k p q r H a b : Nat) : Nat :=
  if h=1 ∧ k=3 then
    if p=1 ∧ q+r+H=0 then 2*a else p*b+q*a
  else 0

/-- (receipts, requests including each matching's initial cost).
G pair order 01,02,03,12,13,23. H faces opposite 0,1,2,3. -/
def account (m a b c d : Nat) : Nat × Nat :=
  let x := bit m 0
  let y := bit m 1
  let z := bit m 2
  let u := bit m 3
  let v := bit m 4
  let w := bit m 5
  let A := bit m 6
  let B := bit m 7
  let C := bit m 8
  let D := bit m 9
  let K := u+v+w
  let L := y+z+w
  let N := x+z+v
  let O := x+y+u
  let e := miss A K
  let f := miss B L
  let g := miss C N
  let i := miss D O
  let one := x*w*((y+z)*a+(u+v)*b+e*b+f*a+g*d+i*c)
  let two := y*v*((x+z)*a+u*b+w*c+e*c+f*d+g*a+i*b)
  let three := z*u*((x+y)*a+v*b+w*c+e*d+f*c+g*b+i*a)
  let debit := (x*w+y*v+z*u)*2*a
  let first := face A K x y z B b c + face B L x u v A a c
  let last := face C N y u w A a b + face D O z v w A a b
  (one+two+three, debit+first+last)

def test (m a b c d : Nat) : Bool :=
  let r := account m a b c d
  decide (r.2 ≤ r.1)

def passes (m : Nat) : Bool :=
  test m 1 1 1 1 && test m 0 1 1 1 && test m 0 0 1 1 && test m 0 0 0 1

-- m < 960 precisely excludes the 64 assignments with all faces present.
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem allMasks : (List.range 960).all passes = true := by decide +kernel

theorem localTests (m : Nat) (h : m < 960) : passes m = true :=
  (List.all_eq_true.mp allMasks) m (List.mem_range.mpr h)

open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K]

/-- Linear extension from the four rays of the sorted cone. The
    coefficients are receipts minus requests. -/
theorem monotoneCone (a b c d A B C D : K)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (h0 : 0 ≤ A+B+C+D) (h1 : 0 ≤ B+C+D)
    (h2 : 0 ≤ C+D) (h3 : 0 ≤ D) :
    0 ≤ a*A+b*B+c*C+d*D := by
  have s0 := OrderedRing.mul_nonneg ha h0
  have s1 := OrderedRing.mul_nonneg (show 0 ≤ b-a by grind) h1
  have s2 := OrderedRing.mul_nonneg (show 0 ≤ c-b by grind) h2
  have s3 := OrderedRing.mul_nonneg (show 0 ≤ d-c by grind) h3
  grind

/-- Denominator-cleared nontrivial price bounds for b ≤ a ≤ 2b. -/
theorem price (a b : K) (h : b ≤ a) (h' : a ≤ b+b) :
    a*b+b*(2*b-a)=2*b*b ∧ 0 ≤ 2*b-a ∧
    2*b-a ≤ b ∧ a*(2*b-a) ≤ b*b := by
  have h0 := OrderedRing.mul_nonneg (show 0 ≤ a-b by grind) (show 0 ≤ a-b by grind)
  grind

/-- Arithmetic-geometric mean in the integral over ranks. -/
theorem rank (r t : K) : 2*r*t ≤ r*r+t*t := by
  by_cases h : r ≤ t
  · have h0 := OrderedRing.mul_nonneg (show 0 ≤ t-r by grind) (show 0 ≤ t-r by grind)
    grind
  · have h0 := OrderedRing.mul_nonneg (show 0 ≤ r-t by grind) (show 0 ≤ r-t by grind)
    grind

end Tetrahedron.Ordered
#print axioms Tetrahedron.Ordered.localTests
#print axioms Tetrahedron.Ordered.monotoneCone
#print axioms Tetrahedron.Ordered.price
#print axioms Tetrahedron.Ordered.rank
