import Std

/-!
Finite lemmas for the marked half-integral law and the junction of
three unit paths in a binary hierarchy. The graph hypotheses and
the inductive attachment of subtrees are external to this file.
-/
namespace Ports

set_option maxHeartbeats 4000000
set_option maxRecDepth 9000

structure Row where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  m : Nat

/-- A two-bit mask of size two on four ports, followed by
a fair choice of position for a supplementary double. -/
def masks : List Nat := [3,5,6,9,10,12]

def fill (s i : Nat) : Nat × Nat :=
  if s == 0 then if i == 0 then (2,0) else (0,2)
  else (s % 2, s / 2)

def attach (s i : Nat) : Row :=
  let l := fill (s%4) i
  let r := fill (s/4) i
  ⟨l.1,l.2,r.1,r.2,l.1+l.2⟩

def valid (s : Nat) (r : Row) : Bool :=
  r.a%2 + 2*(r.b%2) + 4*(r.c%2) + 8*(r.d%2) == s &&
  r.a+r.b == r.m && r.c+r.d == r.m && (r.m == 1 || r.m == 2)

def checkAttach : Bool :=
  let W := masks.flatMap (fun s => [0,1].map (attach s))
  (masks.all fun s => [0,1].all (fun i => valid s (attach s i))) &&
  W.length == 12 && (W.map Row.a).sum == 8 && (W.map Row.b).sum == 8 &&
  (W.map Row.c).sum == 8 && (W.map Row.d).sum == 8 &&
  W.countP (fun r => r.m == 1) == 8 && W.countP (fun r => r.m == 2) == 4

theorem marked : checkAttach = true := by decide +kernel

/-- A tight cut splitting one unit and putting one complete unit
on each side is impossible. The opposite-color inequalities are
the degree-two lower bounds for the two parts missing the split end. -/
theorem splitImpossible (q a b : Nat) (h : 0 < q)
    (red : 2*q ≤ q+a) (blue : 2*q ≤ q+b)
    (tight : a+b+q = 2*q) : False := by omega

/-- The three same-color link groups at the junction are equal halves. -/
theorem halfWeights (q x y z : Nat)
    (a : x+y = q) (b : y+z = q) (c : z+x = q) :
    2*x = q ∧ 2*y = q ∧ 2*z = q := by omega

def arms : List Nat := [0,1,2]
def copies (i j r : Nat) : Nat :=
  if i == j then 0 else if r == i || r == j then 1 else 0

def deg (i r : Nat) := (arms.map (fun j => copies i j r)).sum

/-- The two identical color paths in the three rows. The two edges
out of each arm have activity different from its parity in the block.
Every arm has totals (1,1,2) in some order. -/
def checkJunction : Bool :=
  arms.all fun i =>
    (arms.all fun r => deg i r == (if r == i then 2 else 1)) &&
    (arms.all fun j => i == j ||
      ((arms.map (copies i j)).sum == 2 &&
      copies i j i == 1 && deg i i % 2 == 0))

theorem junction : checkJunction = true := by decide +kernel

#print axioms marked
#print axioms splitImpossible
#print axioms halfWeights
#print axioms junction

end Ports
