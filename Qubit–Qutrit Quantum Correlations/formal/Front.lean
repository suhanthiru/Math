import Lean

/-!
Integer verification of the covariance curve on the entire nonnegative
ray. Matrices are the coefficients at powers 0,1,2 of u=t-1.
See the paper for the passage from these finite equalities and signs to
a continuous matrix inequality. Uses native_decide.
-/
namespace CQC.Front
open Lean
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
abbrev Row := Array Int
abbrev Mat := Array Row
abbrev C := Int × Int
abbrev Herm := Array (Array C)


structure Cert where
  t : String
  weak : Option String
  den : Int
  coeff : Array Mat
  congruence : Array Mat
  deriving FromJson, Inhabited

def fileData : String := include_str "../inputs/front.json"
def inputData : Cert :=
  match Json.parse fileData >>= (fun j => fromJson? (α := Cert) j) with
  | .ok x => x
  | .error _ => default

def setup (d : Cert) : Bool := Id.run do
  if d.t != "1" || d.weak.isSome || d.den != 172800000000 then return false
  if d.coeff.size != 3 then return false
  for b in d.coeff do
    if b.size != 60 || !(b.all (fun r => r.size == 120)) then return false
    for i in [0:60] do
      for j in [i+1:60] do
        if b[i]![j]! != b[j]![i]! then return false
  let W := d.congruence.flatten
  return W.size == 120 && W.all (fun r => r.size == 120)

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


def test (C : Cert) (v : Row) : Bool := Id.run do
  let S := herm v
  let T := rotate S
  let w := coords T
  if herm w != T then return false
  let h := C.den
  let G := C.coeff
  let B := G.map fun b => b.map fun r => r.extract 60 120
  for d in dirs do
    let x := features v d
    let y := features w d
    if x.size != 60 || y.size != 60 then return false
    let (m,n) := costs S d
    let (p,q) := costs T d
    let a := G.map fun g => evalForm g x x
    let b := G.map fun g => evalForm g y y
    for t in #[(1:Int),2,5] do
      let z := t-1
      let u := 4*t*t-t-2
      if 2*(a[0]!+z*a[1]!+z*z*a[2]!) != h*(2*(t+1)*m+u*n) then return false
      if 2*(b[0]!+z*b[1]!+z*z*b[2]!) != h*(2*(t+1)*p+u*q) then return false
  for i in [0:2] do
    let x := features v (dirs[i]!)
    let U := jordan S (dirs[i]!)
    for j in [0:2] do
      let y := features w (dirs[j]!)
      let V := rotate (jordan T (dirs[j]!)) true
      let m := ip S S * ip U V - ip S U * ip S V
      let a := B.map fun b => evalForm b x y
      for t in #[(1:Int),2,5] do
        let z := t-1
        if 4*(a[0]!+z*a[1]!+z*z*a[2]!) != -3*h*t*m then return false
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
          if !test c v then return none
          n := n+30
  return some n


def gram (G : Mat) : Mat := Id.run do
  let mut M := G
  for i in [0:60] do
    let mut v := #[]
    for j in [0:60] do
      v := v.push (G[j]![60+i]!)
    M := M.push (v ++ (G[i]!).extract 0 60)
  return M

-- A successful modular elimination implies nonzero determinant over Z.
def full (W : Mat) : Bool := Id.run do
  let mut U := W
  for i in [0:120] do
    let mut h := i
    while h < 120 && U[h]![i]! % 1009 == 0 do
      h := h+1
    if h == 120 then return false
    let x := U[h]!
    U := (U.set! h (U[i]!)).set! i x
    for j in [i+1:120] do
      let mut y := U[j]!
      let b := y[i]!
      if b != 0 then
        for k in [i:120] do
          y := y.set! k ((x[i]!*y[k]!-b*x[k]!)%1009)
        U := U.set! j y
  return true

-- Row action and dot product for the congruence.
def lin (x : Row) (M : Mat) : Row := Id.run do
  let mut r := Array.replicate 120 (0:Int)
  for i in [0:120] do
    if x[i]! != 0 then
      let s := M[i]!
      for j in [0:120] do
        r := r.set! j (r[j]!+x[i]!*s[j]!)
  return r
def dot (x y : Row) : Int := Id.run do
  let mut u := 0
  for j in [0:120] do
    if x[j]! != 0 then u := u+x[j]!*y[j]!
  return u

-- Polynomials in ascending order, empty array for zero.
def trim (r : Row) : Row := Id.run do
  let mut n := r.size
  while n != 0 && r[n-1]! == 0 do n := n-1
  return r.extract 0 n

def diffprod (a b c d : Row) : Row := Id.run do
  let mut z := Array.replicate (max (a.size+b.size) (c.size+d.size)) (0:Int)
  for i in [:a.size] do
    for j in [:b.size] do
      z := z.set! (i+j) (z[i+j]!+a[i]!*b[j]!)
  for i in [:c.size] do
    for j in [:d.size] do
      z := z.set! (i+j) (z[i+j]!-c[i]!*d[j]!)
  return trim z

def exactDiv (a b : Row) : Option Row := Id.run do
  if b.size == 0 then return none
  let mut r := a
  let m := a.size+1-b.size
  let mut z := Array.replicate m (0:Int)
  for t in [:m] do
    let j := m-1-t
    let q := r[j+b.size-1]! / b[b.size-1]!
    z := z.set! j q
    for k in [:b.size] do
      r := r.set! (j+k) (r[j+k]!-q*b[k]!)
  if r.any (fun x => x != 0) then return none
  return some (trim z)

-- U is a symmetric block with polynomial entries.
def eliminate (U : Array Mat) : Option Nat := Id.run do
  let mut A := U
  let mut d : Row := #[1]
  let mut r := 0
  for i in [:U.size] do
    let head := A[i]!
    let a := head[i]!
    if a.isEmpty then
      for j in [i+1:U.size] do
        if !(head[j]!).isEmpty then return none
    else
      if a.any (fun x => x < 0) then return none
      for j in [i+1:U.size] do
        let mut v := A[j]!
        for k in [j:U.size] do
          let z := diffprod a (v[k]!) (head[j]!) (head[k]!)
          match exactDiv z d with
          | none => return none
          | some y => v := v.set! k y
        A := A.set! j v
      d := a
      r := r+1
  return some r

def signs (c : Cert) : Option Nat := Id.run do
  if !setup c then return none
  let W := c.congruence.flatten
  if !full W then return none
  let G := c.coeff.map gram
  let mut rank := 0
  let mut start := 0
  for block in c.congruence do
    let mut A := #[]
    for x in block do
      let ys := G.map (lin x)
      for j in [:start] do
        if ys.any (fun v => dot (W[j]!) v != 0) then return none
      A := A.push (block.map fun u => trim (ys.map (dot u)))
    match eliminate A with
    | none => return none
    | some r => rank := rank+r
    start := start+block.size
  return some rank

theorem checks : grid inputData = some 14850 := by native_decide
theorem polynomial_pivots : signs inputData = some 111 := by native_decide

#print axioms checks
#print axioms polynomial_pivots
end CQC.Front
