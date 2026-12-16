import Std

/-!
The 2100 Bernstein signs in the proof of convexity in (sum, sum of squares).
All interpolation is on equally spaced grids. The inverse Bernstein
matrices are multiplied by positive integer denominators. Their products
with the forward evaluation matrices are checked as well.

The theorem checks the integer test, not the analytic reduction of the
entropy or any claims about real differentiation. It uses native_decide.
-/

namespace CQC.LiftGrid
abbrev Mat := Array (Array Int)
set_option maxHeartbeats 2000000
def I6 : Mat := #[
 #[600,0,0,0,0,0,0],
 #[-870,3600,-4500,4000,-2250,720,-100],
 #[908,-5328,12060,-12320,7380,-2448,348],
 #[-681,4536,-12555,18000,-12555,4536,-681],
 #[348,-2448,7380,-12320,12060,-5328,908],
 #[-100,720,-2250,4000,-4500,3600,-870],
 #[0,0,0,0,0,0,600]]
def I3 : Mat := #[#[6,0,0,0],#[-5,18,-9,2],#[2,-9,18,-5],#[0,0,0,6]]
def I4 : Mat := #[#[36,0,0,0,0],#[-39,144,-108,48,-9],#[26,-128,240,-128,26],
 #[-9,48,-108,144,-39],#[0,0,0,0,36]]

def choose : Nat → Nat → Int
| 0,0 => 1
| 0,_+1 => 0
| _+1,0 => 1
| n+1,k+1 => choose n k + choose n (k+1)

def inverseOk (M : Mat) (n : Nat) (b : Int) : Bool :=
  let ids := List.range (n+1)
  M.size == n+1 && ids.all fun i =>
    M[i]!.size == n+1 && ids.all fun j =>
      let entry := (ids.map fun k => M[i]![k]! * choose n j *
        (Int.ofNat k)^j * (Int.ofNat (n-k))^(n-j)).sum
      entry == (if i == j then b*(Int.ofNat n)^n else 0)

-- t,h,w are coordinates in units of 1/D. The output is 10*D^9*P.
def D : Int := 24000
def value (t h w : Int) : Int :=
  let e := D^3-t*h^2
  let n := t*h*(D-h)*D+w*e
  let a := (D-t)*(D-h)*((2*D-t)*h-D^2)
  let b := (D-t)*(3*h*D^2-D^3-(4*D-t)*h^2)+D*t*h*(D-h)
  let c := D^2+t*h-2*h^2
  let k := a*D^2+b*w*D+c*w^2*D^2+e*w^3
  10*(D+w)*k*D^2 + 3*h*(2*(D-t)*D+(2*D-t)*w)*((D-t)*D-w^2)*n

def ts : Array Int := #[0,9000,15000,19200,21600,22500]
def hs : Array Int := #[16008,17448,18864,20328,21576,22200]
def ws : Array Int := #[0,4800,9600,24000]

def coord (v : Array Int) (k i n : Nat) : Int :=
  v[k]! + (v[k+1]!-v[k]!) * Int.ofNat i / Int.ofNat n

-- Use the flattening (i,j,k) |-> 20i+5j+k.
def grid (r s : Nat) : Array Int :=
  ((List.range 140).map fun m =>
    let i := m/20
    let j := (m/5)%4
    let k := m%5
    value (coord ts r i 6) (coord hs r i 6 - 40*Int.ofNat j) (coord ws s k 4)).toArray

def transform (M : Mat) (stride : Nat) (y : Array Int) : Array Int :=
  ((List.range 140).map fun m =>
    let i := (m/stride)%M.size
    let o := m - i*stride
    ((List.range M.size).map fun j => M[i]![j]! * y[o+j*stride]!).sum).toArray

def coeffs (r s : Nat) := transform I4 1 (transform I3 5 (transform I6 20 (grid r s)))

def mins : Mat := #[#[9986,2749,10862],#[1657,1324,24053],#[316,3988,50643],
    #[281,9916,65949],#[36,12437,57233]]

def boxOk (r s : Nat) : Bool :=
  let Y := coeffs r s
  let lo := mins[r]![s]!
  let scale := 10*D^9*600*6*36
  Y.size == 140 && decide (0 < lo) &&
  Y.all (fun u => decide (lo * scale ≤ 1000000*u)) &&
  Y.any (fun u => decide (1000000*u < (lo+1)*scale))

def exactGrid (v : Array Int) (n : Int) : Bool :=
  v.all fun x => x % n == 0

theorem inverses :
    inverseOk I6 6 600 && inverseOk I3 3 6 && inverseOk I4 4 36 := by
  native_decide

theorem all_signs :
    exactGrid ts 6 && exactGrid hs 6 && exactGrid ws 4 &&
    (List.range 5).all (fun r => (List.range 3).all (boxOk r)) := by
  native_decide

#print axioms inverses
#print axioms all_signs
end CQC.LiftGrid
