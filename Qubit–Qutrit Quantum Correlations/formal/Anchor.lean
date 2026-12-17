import Lean

/-!
Exact checks on the four compact intervals of the quantitative anchor
argument. We homogenize directly with x/w=(l+r*u)/(20+20*u) in integer
coordinates. The paper explains why these tests suffice.
-/
namespace CQC.Anchor

structure Pol where
  c : Array Int
  deriving Inhabited, Repr

def plus (p q : Pol) (s : Int) : Pol := Id.run do
  let mut a := Array.replicate (max p.c.size q.c.size) (0:Int)
  for i in [:p.c.size] do a := a.set! i (p.c[i]!)
  for i in [:q.c.size] do a := a.set! i (a[i]!+s*q.c[i]!)
  return ⟨a⟩

instance : Add Pol := ⟨fun p q => plus p q 1⟩
instance : Sub Pol := ⟨fun p q => plus p q (-1)⟩
instance (n : Nat) : OfNat Pol n := ⟨⟨#[Int.ofNat n]⟩⟩
instance : Mul Pol where
  mul p q := Id.run do
    let mut a := Array.replicate (p.c.size+q.c.size-1) (0:Int)
    for i in [:p.c.size] do
      for j in [:q.c.size] do
        a := a.set! (i+j) (a[i+j]!+p.c[i]!*q.c[j]!)
    return ⟨a⟩

def terms (j : Nat) : Array Pol := Id.run do
  let steps : Array Int := #[0,7,8,12,20]
  let x : Pol := ⟨#[steps[j]!,steps[j+1]!]⟩
  let w : Pol := ⟨#[20,20]⟩
  let w2 := w*w
  let w3 := w2*w
  let w4 := w3*w
  let s := w2-x*x
  let R := (5*w-x)*(6*w4*w-(w+x)*x*x*x*x)
  if j == 0 then
    let z := 45*w+97*x
    return #[225*R-w4*z*z,30*(5*w-x)*s-z*(w+x)*w]
  let e := 24*w4*w-(w+x)*(w2+x*x)*s
  let m := x*x*(w+x)
  let L := if j == 1 then (1:Pol) else w2+9*x*w-6*x*x
  let M := if j == 1 then (1:Pol) else 6*w*(w-x)
  let b := 4*L*L-L*M-2*M*M
  let c := 3*L*M
  let z := (3*w+x)*L+4*x*M
  let mut a := #[L,L-M,L*L*R-w4*z*z]
  let mut p := 4*c*c*m-x*s*b*b
  let mut q := 4*c*c*m+x*s*(2*c-b)*(2*c-b)
  let mut d := 4*c*c*w3
  if j == 3 then
    a := a.push (3*b-4*c)
    p := 18*w*L*m-x*(w+x)*(b-c)
    q := 18*w*L*m
    d := 18*w4*L
  let harm := e*((p+q)*(p+q)+4*p*q)-12*w3*(w+x)*(w+x)*d*(p+q)
  return a ++ #[p,q,harm]

def check : Bool := Id.run do
  for j in [:4] do
    let a := terms j
    if a.size != #[2,6,6,7][j]! then return false
    for i in [:a.size] do
      let b := (a[i]!).c
      if b.isEmpty then return false
      if j == 1 && i == 1 then
        if b.any (fun v => v != 0) then return false
      else if j == 3 && i == 2 then
        if b.size != 11 || b[0]! <= 0 || b[10]! != 0 || b[9]! != 0 then return false
        if b.any (fun v => v < 0) then return false
      else
        if b.any (fun v => v <= 0) then return false
  return true

theorem scalar_certificate : check = true := by native_decide
#print axioms scalar_certificate
end CQC.Anchor
