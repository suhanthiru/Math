import Std
/- The word enumeration and arithmetic in the five-edge parity proof.
   v_i is incident with edges i-1 and i. A mask s marks the negative
   signs, not the odd vertices. Bit i in odd s records a sign change. -/
namespace Pent

def pos := [0,1,2,3,4]
def on (m i : Nat) : Bool := m.testBit i
def values := List.range 32
def odd (s : Nat) := pos.foldl (fun m i =>
  if on s i == on s ((i+4)%5) then m else m+2^i) 0
abbrev Pair := Nat × Nat
def L2 : List Pair := [(0,1),(0,2),(1,3),(2,4),(3,4)]
def R2 : List Pair := [(0,3),(0,4),(1,2),(1,4),(2,3)]
def L3 : List Pair := [(0,1),(0,3),(1,2),(2,3)]
def R3 : List Pair := [(0,2),(0,4),(1,3),(1,4),(2,4),(3,4)]

def between (x y i : Nat) := decide (min x y < i ∧ i < max x y)
def possible (s : Nat) (E : List Pair) (i j : Nat) : Bool :=
  pos.any fun k =>
    k != i && E.contains (min j k,max j k) &&
    match pos.filter (fun p => p != i && p != j && p != k) with
    | [p,q] => (between i k p == between i k q) ||
               (on s i != on s k) || (on s p == on s q)
    | _ => false

def allow (s : Nat) (E : List Pair) : Bool :=
  E.all fun (i,j) => possible s E i j && possible s E j i

def test (L R : List Pair) (out : List Nat) :=
  values.all fun s => (allow s L && allow s R) == out.contains (odd s)

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
theorem parity :
    test L2 R2 [0,18,15,29] = true ∧
    test L3 R3 [0,10,23,29] = true := by decide +kernel

def jump (s m i : Nat) : Int :=
  (if on s i then -1 else 1) * (if on m i then -2 else 1)

def gray (h : Int) : Nat := [0,1,3,2][(h%4).toNat]!

def read (s m : Nat) := pos.foldl (fun (t : Int × List Nat) i =>
    let q := t.1+jump s m i
    (q,t.2 ++ [gray q ^^^ gray t.1])) (0,[])

def useWord (E : List Pair) (s m : Nat) : Bool :=
  let (h,w) := read s m
  h == -4 && E.any fun (i,j) => w.count w[i]! == 1 && w.count w[j]! == 1

def choices (E : List Pair) (s : Nat) := values.filter (useWord E s)
def fixed (E : List Pair) (s : Nat) :=
  let a := choices E s
  pos.filter fun j =>
    a.all fun m => !(a.contains (m ^^^ (1 <<< j) ^^^ (1 <<< ((j+4)%5))))

theorem rims :
    fixed L3 0 = [0,1,2,3,4] ∧
    fixed R2 0 = [0,2,3] ∧
    fixed R2 14 = [0,1,2,3,4] ∧
    choices R2 14 = [19,25] ∧
    read 14 19 = (-4,[3,3,2,1,3]) ∧ read 14 25 = (-4,[3,2,1,3,3]) := by
  decide +kernel

/-- Compare 12 and 23 to a fixed odd height from 03, 04 or 14.
    Units are half a height step. The disk misses vertex 0. -/
theorem disk (u v : Int) (h : u=v)
    (p3 : u+6=3 ∨ u+6= -3)
    (q2 : v-6=3 ∨ v-6= -3) : False := by omega

/-- If two height steps have the same signed residue mod three then
    the difference divided by three cannot increase on a positive
    directed edge of the first height or decrease there by two. -/
theorem predecessor (u v a b : Int) (hu : a=1 ∨ a=2)
    (hv : b=1 ∨ b=2 ∨ b= -1 ∨ b= -2)
    (eq : b=a+3*(v-u)) : v ≤ u ∧ u ≤ v+1 := by omega

#print axioms parity
#print axioms rims
#print axioms disk
#print axioms predecessor
end Pent
