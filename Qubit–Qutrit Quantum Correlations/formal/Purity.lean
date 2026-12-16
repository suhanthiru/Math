import Std
/-!
Independent integer tests for the qutrit marginal purity criterion.
The entropy, measurement and interval arguments are mathematical proofs
in manuscript/purity.tex. This file verifies their finite sign conditions.
-/
namespace CQC.Purity
set_option maxHeartbeats 1000000

-- A(s) = (T(s)-1)/s. Use terms 0,...,36 and 1024 intervals.
def curve : Bool := Id.run do
  let D : Int := 1024
  let N := ((List.range 37).map fun i => (2*Int.ofNat i+3)).foldl (· * ·) (1:Int)
  let H := N*D^36
  for i in [0:1024] do
    let x : Int := i
    let mut y : Int := 0
    for j in [0:37] do
      y := y + (N/(2*Int.ofNat j+3))*x^j*D^(36-j)
    if 10*D*((x-2*D)*y+D*H) >= 31*(D-x-1)^2*y then return false
  return true

-- Quadratic-form comparisons at all vertices.
abbrev Mat := Array (Array Int)
def pd (M : Mat) : Bool :=
  let a := M[0]![0]!
  let b := M[0]![1]!
  let c := M[0]![2]!
  let d := M[1]![1]!
  let e := M[1]![2]!
  let f := M[2]![2]!
  let s := a*d+a*f+d*f-b*b-c*c-e*e
  let t := a*d*f+2*b*c*e-a*e^2-d*c^2-f*b^2
  a+d+f > 0 && s > 0 && t > 0

-- delta = j/24. Scale every entry by 345600.
def matrix (j : Int) (p b : Array Int) : Mat :=
  let y := #[16+j,8-j,0]
  let x := p.map fun t => 8+j*t
  let val := fun (i k : Nat) =>
    let c := if i == k then (2:Int) else 1
    let q := if i == k then 24*y[i]! else 0
    (321408+61200*j)*c-25*b[i]!*b[k]!*
      (3*x[i]!*x[k]!+x[i]!*y[k]!+y[i]!*x[k]!+q)
  #[0,1,2].map fun i => #[0,1,2].map fun k => val i k

def vertices : Option Nat := Id.run do
  let mut cnt := 0
  let signs : Array Int := #[-1,0,1]
  for i in signs do
    for j in signs do
      if i == j then continue
      for mask in [0:8] do
        let b : Array Int := #[0,1,2].map fun n =>
          if Nat.testBit mask n then 5 else 2
        let M := fun j0 => matrix j0 #[i,j,-i-j] b
        let A := M 0
        let B := M 2
        let C := M 1
        let Y : Mat := #[0,1,2].map fun r => #[0,1,2].map fun s =>
          (4:Int)*C[r]![s]!-A[r]![s]!-B[r]![s]!
        if !(pd A && pd B && pd Y) then return none
        cnt := cnt+3
  return some cnt

-- Find a candidate upper bound for sqrt(z/2), checked by squaring below.
def ceilRoot (z : Int) : Int := Id.run do
  let mut a : Int := 0
  let mut b : Int := 2000000
  for _ in [0:23] do
    let c := (a+b)/2
    if 2*c^2 >= z then b := c else a := c
  return b

-- Mesh 1/1440.  Unit 1/m.  L/W lower bounds ell and U/W upper
-- bounds sqrt(2a) times the transfer constant.
def grid : Option Nat := Id.run do
  let m : Int := 1440000
  let W := 1000*m^2
  let B := 5*m/12
  let mut cnt := 0
  for i in [0:120] do
    let d := 1000*((i:Int)+1)
    let A := m/3-d
    let z := m^2/48-3*(d-1000)^2
    let h := ceilRoot z
    if h < 0 || 2*h^2 < z then return none
    for j in [0:148] do
      let v := 1000*((j:Int)+1)
      let y := z-2*(v-1000)^2
      if y < 0 then break
      let e := ceilRoot y
      if e < 0 || 2*e^2 < y then return none
      let U := 1000*m*e+4245*d*v
      let L := W/3-500*m*d-m*min (500*h) (289*e+500*v)-v*(1000*v+1415*e)
      if 4*U^2*m*(m-A)*225*125^2 >= 9*W^2*2*A^2*16*67^2 then return none
      let lhs := 2*A*L-U*h
      let rhs := 43*175*m*A*B*(4*L^2+U^2) +
        (40*A*m+518*h^2)*U^2*31*(93*m+425*d)
      if lhs <= 0 || 35000*m*lhs^2 <= rhs then return none
      cnt := cnt+1
  return some cnt

theorem curvature_signs : curve = true := by native_decide
theorem vertex_signs : vertices = some 144 := by native_decide
theorem purity_grid : grid = some 13974 := by native_decide
#print axioms curvature_signs
#print axioms vertex_signs
#print axioms purity_grid
end CQC.Purity
