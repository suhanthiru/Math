import Lean

/-!
Exact finite verification of inputs/wy.json for the qutrit information region.
The JSON file is included relative to this file at elaboration time.
Integer pairs represent a + b sqrt(-3). No floating point computation.
The formal statement is the grid and pivot computation. The interpolation
and matrix arguments that give its mathematical meaning are in the paper.
-/
namespace CQC.OneLabel
open Lean
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

abbrev Row := Array Int
abbrev Mat := Array Row
abbrev C := Int × Int
abbrev Herm := Array (Array C)

structure Cert where
  denominator : Int
  V : Mat
  W : Mat
  L : Mat
  Z : Mat
  deriving FromJson, Inhabited

def fileData : String := include_str "../inputs/wy.json"
def inputData : Cert :=
  match Json.parse fileData >>= (fun j => fromJson? (α := Cert) j) with
  | .ok x => x
  | .error _ => default

def shape (A : Mat) (n : Nat) : Bool :=
  A.size == n && A.all (fun r => r.size == n)

def setup (d : Cert) : Bool :=
  d.denominator == 1036800 && #[d.V,d.W,d.L,d.Z].all (fun a => shape a 60)

-- The three weight groups give (a² + 3b²)².
def remainder (i : Nat) : Int :=
  if #[27,37,45].contains i then 1 else
  if #[32,42,50].contains i then 6 else
  if #[51,56,59].contains i then 9 else 0

def gram (d : Cert) (kind : Nat) : Mat := Id.run do
  let mut A : Mat := #[]
  for i in [0:120] do
    let r := i % 60
    let mut row : Row := #[]
    for j in [0:120] do
      let c := j % 60
      if i / 60 == j / 60 then
        let a : Int := if i < 60 then 6 else 2
        let z := if kind == 2 && r == c then 453600 * remainder r else 0
        row := row.push (if kind == 1 then d.L[r]![c]! else a * (d.V[r]![c]! - z))
      else
        let (k,l) := if i < 60 then (r,c) else (c,r)
        row := row.push (if kind == 1 then d.Z[k]![l]! else 3*d.W[k]![l]!)
    A := A.push row
  return A

-- Option.none reports any failure, including division with a remainder.
-- Only entries above and on the diagonal are read after the symmetry test.
def elimination (M : Mat) : Option Nat := Id.run do
  if !shape M 120 then return none
  for i in [0:120] do
    for j in [i+1:120] do
      if M[i]![j]! != M[j]![i]! then return none
  let mut A := M
  let mut previous : Int := 1
  let mut rank : Nat := 0
  for i in [0:120] do
    let head := A[i]!
    let a := head[i]!
    if a < 0 then return none
    if a == 0 then
      for j in [i+1:120] do
        if head[j]! != 0 then return none
    else
      for j in [i+1:120] do
        let mut row := A[j]!
        for k in [j:120] do
          let v := a*row[k]! - head[j]!*head[k]!
          let u := v/previous
          if u*previous != v then return none
          row := row.set! k u
        A := A.set! j row
      previous := a
      rank := rank+1
  return some rank

def ids := #[0,1,2]
def herm (t : Row) : Herm :=
  ids.map fun i => ids.map fun j =>
    if i == j then (t[i]!,0)
    else (t[6-i-j]!, (if (j+3-i)%3 == 1 then 1 else -1)*t[9-i-j]!)

def coords (A : Herm) : Row :=
  #[A[0]![0]!.1, A[1]![1]!.1, A[2]![2]!.1,
    A[1]![2]!.1, A[2]![0]!.1, A[0]![1]!.1,
    A[1]![2]!.2, A[2]![0]!.2, A[0]![1]!.2]

def rotatedEntry (A : Herm) (r c : Nat) (inv : Bool) : C := Id.run do
  let mut x : Int := 0
  let mut y : Int := 0
  for i in ids do
    for j in ids do
      let k := if inv then (6+i*r-j*c)%3 else (6+j*c-i*r)%3
      let (a,b) := A[i]![j]!
      let (u,v) : C := if k == 0 then (2,0) else if k == 1 then (-1,1) else (-1,-1)
      x := x+a*u-3*b*v
      y := y+a*v+b*u
  return (x,y)

-- Six times Fourier conjugation.
def rotate (A : Herm) (inv : Bool := false) : Herm :=
  ids.map fun i => ids.map fun j => rotatedEntry A i j inv

def jordan (A : Herm) (d : Row) : Herm :=
  ids.map fun i => ids.map fun j =>
    let k := d[i]!+d[j]!
    let (x,y) := A[i]![j]!
    (k*x,k*y)

def ip (A B : Herm) : Int := Id.run do
  let mut u : Int := 0
  for i in ids do
    for j in ids do
      let (a,b) := A[i]![j]!
      let (x,y) := B[i]![j]!
      u := u+a*x+3*b*y
  return u

def sq (z : C) : Int := z.1*z.1+3*z.2*z.2

def costs (A : Herm) (d : Row) : Int × Int := Id.run do
  let n := ids.map fun i => (A[i]!).foldl (fun a z => a+sq z) (0:Int)
  let mut variance : Int := 0
  let mut skew : Int := 0
  for i in ids do
    for j in [i+1:3] do
      let v := d[i]!-d[j]!
      variance := variance+n[i]!*n[j]!*v*v
      skew := skew+sq (A[i]![j]!)*v*v
  return (variance, skew*(n[0]!+n[1]!+n[2]!))

def incident (i j : Nat) : Bool :=
  if i < 3 then i == j else i % 3 != j

def features (t d : Row) : Row := Id.run do
  let mut u : Row := #[]
  for i in [0:9] do
    for j in [i:9] do
      let mut m : Nat := 3
      for k in ids do
        if incident i k || incident j k then
          if m == 3 then m := k
          else u := u.push (t[i]!*t[j]!*(d[k]!-d[m]!))
  return u

def evalForm (A : Mat) (x y : Row) : Int := Id.run do
  let mut z : Int := 0
  for i in [0:60] do
    let v := x[i]!
    if v != 0 then
      let r := A[i]!
      let mut s : Int := 0
      for j in [0:60] do
        if y[j]! != 0 then s := s+r[j]!*y[j]!
      z := z+v*s
  return z

def dirs : Array Row := #[#[1,0,0],#[0,1,0],#[1,1,0]]

def signsAt (g : Cert) (v : Row) : Bool := Id.run do
  let S := herm v
  let T := rotate S
  let w := coords T
  if herm w != T then return false
  let h := g.denominator
  for d in dirs do
    let x := features v d
    let y := features w d
    if x.size != 60 || y.size != 60 then return false
    let (m,n) := costs S d
    let (p,q) := costs T d
    if evalForm g.V x x != h*m || evalForm g.L x x != h*n ||
       evalForm g.V y y != h*p || evalForm g.L y y != h*q then return false
  for i in [0:2] do
    let x := features v (dirs[i]!)
    let A := jordan S (dirs[i]!)
    for j in [0:2] do
      let y := features w (dirs[j]!)
      let B := rotate (jordan T (dirs[j]!)) true
      let target := ip S S * ip A B - ip S A * ip S B
      if 2 * (evalForm g.W x y + evalForm g.Z x y) != -h * target then return false
  return true

def grid (c : Cert) : Option Nat := Id.run do
  if !setup c then return none
  let mut n := 0
  for i in [0:9] do
    for j in [i:9] do
      for k in [j:9] do
        for l in [k:9] do
          let mut v := Array.replicate 9 (0:Int)
          for s in #[i,j,k,l] do
            v := v.set! s (v[s]!+1)
          if !signsAt c v then return none
          n := n+16
  return some n

def ranks (d : Cert) : Array (Option Nat) :=
  if setup d then #[0,1,2].map (fun i => elimination (gram d i)) else #[]

theorem matrix_check : ranks inputData = #[some 102,some 93,some 102] := by native_decide
theorem polynomial_grid : grid inputData = some 7920 := by native_decide

#print axioms matrix_check
#print axioms polynomial_grid
end CQC.OneLabel
