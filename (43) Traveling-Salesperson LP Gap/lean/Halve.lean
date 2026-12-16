import Std

/-! Local five-vertex replacement used in the thin-cut construction.
  The first vertex of each pair is connected to the second by a unit.
  Vertex c always retains the old unit leading out of the replacement.
  Vertex a receives the first unsplit port. The last digit before the
  six internal edge counts says which capital-letter vertex receives
  the odd copy on the split port. Only port parities enter this check.
-/
namespace Halve
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

structure Row where
  m : Nat
  i : Nat
  j : Nat
  v : Nat
  x : Nat
  y : Nat
  ab : Nat
  ac : Nat
  bc : Nat
  AB : Nat

def ok (r : Row) : Bool :=
  r.i ≤ 1 && r.j ≤ 1 && r.v ≤ r.j &&
  0 < r.x && r.x ≤ 2 && 0 < r.y && r.y ≤ 2 &&
  r.ab ≤ 2 && r.ac ≤ 2 && r.bc ≤ 2 && r.AB ≤ 2 &&
  -- connectivity on contracting x and y
  0 < r.ab+r.AB+r.ac && 0 < r.ab+r.AB+r.bc && 0 < r.ac+r.bc &&
  -- degrees a, b, c, A, B, with port parities
  (r.i+r.x+r.ab+r.ac)%2 == 0 && (r.y+r.ab+r.bc)%2 == 0 &&
  (r.i+r.j+r.ac+r.bc)%2 == 0 && (r.x+r.AB+(r.j-r.v))%2 == 0 &&
  (r.y+r.AB+r.v)%2 == 0

def load (L : List Row) (f : Row → Nat) : Nat :=
  (L.map (fun r => r.m * f r)).sum

def check (L : List Row) (s eps t : Nat) (last : Bool) : Bool :=
  let i := if last then 4*eps else 2*s+2*eps-4*t
  let j := if last then 2*s-2*eps else 4*t
  let w := if last then s-eps else t
  (L.all ok) && load L (fun _ => 1) == 3*s+eps &&
  load L Row.i == i && load L Row.j == j &&
  load L (fun r => r.i*r.j) == 0 && 2 * load L Row.v == j &&
  load L Row.x == 4*s && load L Row.y == 4*s &&
  load L Row.ab ≤ 2*w && load L Row.ac ≤ 2*w &&
  load L Row.bc ≤ 4*s-2*w && load L Row.AB ≤ 4*s-2*w &&
  (last || (load L (fun r => (r.j-r.v)*(r.AB%2)) == 0 &&
    load L (fun r => r.AB%2) == 2*s+2*eps-2*t))

def step (t e : Nat) : List Row :=
  [⟨2*t,0,0,0,1,1,0,1,1,1⟩,
   ⟨6-e-2*t,0,0,0,2,2,0,0,2,2⟩,
   ⟨2*t,0,1,0,1,2,1,0,1,0⟩,
   ⟨2*t,0,1,1,2,1,0,0,1,2⟩,
   ⟨12+2*e-4*t,1,0,0,1,1,0,0,1,1⟩]

def lastZero : List Row :=
  [⟨1,0,0,0,1,1,0,1,1,1⟩,⟨1,0,1,0,1,2,1,0,1,0⟩,⟨1,0,1,1,2,1,1,1,0,0⟩]

def lastNinth : List Row :=
  [⟨4,0,0,0,1,1,0,1,1,1⟩,⟨4,0,0,0,1,1,1,0,2,1⟩,
   ⟨4,0,1,0,1,2,1,0,1,0⟩,⟨4,0,1,0,2,1,0,0,1,1⟩,
   ⟨4,0,1,1,2,1,1,1,0,0⟩,⟨4,0,1,1,1,2,0,1,0,1⟩,
   ⟨4,1,0,0,1,1,1,1,0,1⟩]

theorem steps :
    (check (step 0 0) 6 0 0 false &&
     check (step 2 0) 6 0 2 false &&
     check (step 2 1) 6 1 2 false) = true := by decide +kernel

theorem closing :
    (check lastZero 1 0 0 true && check lastNinth 9 1 1 true) = true := by
  decide +kernel

theorem strictCrossing (x y z m : Nat) (a : 0 < x) (b : 0 < y)
    (c : 0 < z) (p : (x+y+z+m)%2 = 0) : 4 ≤ x+y+z+m := by omega

theorem persists (k d : Nat) (hk : 17 ≤ k) (hd : 2*k < d+5) :
    2*(k+3) < 2*d+5 := by omega

#print axioms steps
#print axioms closing
#print axioms strictCrossing
#print axioms persists

end Halve
