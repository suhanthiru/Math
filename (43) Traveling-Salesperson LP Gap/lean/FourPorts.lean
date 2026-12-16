import Std

/-!
Check the doubled-triangle transition used in the half-integral note.
The two sides have two labelled ports apiece. A mask on a side is a
two-bit number. Its multiplicity parity is the parity of its popcount.
q is the integer 12 t. A Boolean heavy pairing is one of the two
crossings. A local table has 48 equiprobable rows. The check includes
empty inputs, full inputs, both double orientations and every choice
of the two preferred crossing pairings.
-/
namespace FourPorts
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

def masks : List Nat := [0,1,2,3]
def choices : List Bool := [false,true]
def odd (x : Nat) : Bool := x == 1 || x == 2

def target (q : Nat) (h : Bool) (a b : Nat) : Nat :=
  if odd a != odd b then 0
  else if odd a then
    if (a == b) == h then 8+2*q else 8-2*q
  else if a == b then 2*q else 8-2*q

/-- 1,2 are singles on either link. 3 is a single on both.
    4 and 5 double the first and second link respectively. -/
def both (m : Nat) : List Nat :=
  List.replicate (m/2) 4 ++ List.replicate (m/2) 5

def request (x : Nat) (same : Bool) : Nat :=
  if same then x else 3-x

def extend (q : Nat) (h left right : Bool) (a b : Nat) : List Nat :=
  let m := target q h a b
  if m = 0 then []
  else if odd a then
    let i := request a left
    let j := request b right
    if i != j then List.replicate (m/2) 1 ++ List.replicate (m/2) 2
    else
      let r := if m > 8 then 2*q else 0
      List.replicate (m-r) i ++ List.replicate r (3-i)
  else if a == b then
    if a == 0 then List.replicate m 3 else both m
  else List.replicate (m/2) 3 ++ both (m/2)

structure Term where
  a : Nat
  b : Nat
  k : Nat

def rows (q : Nat) (h l r : Bool) : List Term :=
  masks.flatMap fun a => masks.flatMap fun b =>
    (extend q h l r a b).map fun k => ⟨a,b,k⟩

def first (k : Nat) : Nat :=
  if k == 4 then 2 else if k == 3 || k == 1 then 1 else 0

def second (k : Nat) : Nat :=
  if k == 5 then 2 else if k == 3 || k == 2 then 1 else 0

def parity (k : Nat) : Nat := (first k)%2 + 2*((second k)%2)

def check (q : Nat) (h l r : Bool) : Bool :=
  let W := rows q h l r
  let t := 2-q/2
  W.length == 48 &&
  (W.map fun x => first x.k).sum == 32 &&
  (W.map fun x => second x.k).sum == 32 &&
  W.all (fun x =>
    x.k ≥ 1 && x.k ≤ 5 && first x.k + second x.k ≥ 1 &&
    (odd x.a == odd (parity x.k)) && (odd x.b == odd (parity x.k))) &&
  masks.all (fun a => masks.all (fun b =>
    (W.countP (fun x => x.a == a && x.b == b)) == target q h a b &&
    (W.countP (fun x => x.a == a && parity x.k == b)) == target t l a b &&
    (W.countP (fun x => x.b == a && parity x.k == b)) == target t r a b))

theorem binary :
    [0,2,4].all (fun q =>
      choices.all (fun h => choices.all (fun l => choices.all (fun r =>
        check q h l r)))) = true := by
  decide +kernel

#print axioms binary

/-- For a two-track crossing at multiplier 4/3, the scaled
connector inequality is equivalent to the XOR test. -/
theorem intersection (empty one two : Nat) :
    6*empty + 3*(one+2*two) ≤ 4*(empty+one+two) ↔
    2*(empty+one+two) ≤ 3*one := by omega

/-- Charge at one block with boundary b. The second inequality uses
the maximal expected tree-isolation probability 1/12. -/
theorem cyclicCharge (b : Nat) (hb : 4 ≤ b) :
    6*b + (20-b) ≤ 10*b := by omega

#print axioms intersection
#print axioms cyclicCharge
end FourPorts
