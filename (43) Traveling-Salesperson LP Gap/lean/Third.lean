import Std

/-!
Finite part of the 45-row third-integral construction. No external
solver, native_decide, generated axioms or Mathlib. The four tables below use
the same base-ten code as cert/third.json, with leading zeroes suppressed.
-/
namespace Third
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

def tables : List (List Nat) := [
 [0,0,0,0,2,2,10,10,21,21,101,101,112,112,112,112,120,120,121,121,200,200,211,211,211,211,222,222,222,222,
  3,30,133,133,233,233,300,313,313,323,323,331,331,332,332],
 [0,0,1,1,2,2,12,12,21,21,100,100,110,110,112,112,120,120,121,121,200,200,211,211,211,211,222,222,222,222,
  3,33,130,133,233,233,300,313,313,323,323,331,331,332,332],
 [0,0,11,11,11,11,12,12,22,22,100,100,100,100,112,112,120,120,121,121,201,201,202,202,210,210,221,221,222,222,
  13,33,130,133,233,233,300,303,313,323,323,331,331,332,332],
 [0,0,11,11,12,12,12,12,21,21,101,101,102,102,110,110,120,120,120,120,201,201,201,201,210,210,222,222,222,222,
  13,33,130,133,233,233,301,303,313,323,323,330,331,332,332]]

def digit (r i : Nat) : Nat :=
  if i = 0 then r / 100 else if i = 1 then r / 10 % 10 else r % 10

def triple : List Nat := [0,1,2]

/-- A mark seen from the second end may require interchanging 0 and 1. -/
def mark (m : Bool) (a : Nat) : Nat := if m && a < 2 then 1-a else a

def mask (odd : Bool) (a : Nat) : Nat :=
  if odd then 2^a else if a = 3 then 0 else 7-2^a

def bit (m k : Nat) : Nat := m / 2^k % 2

def card (m : Nat) : Nat := bit m 0 + bit m 1 + bit m 2

def singles : List (List Nat) := [[6,2,2],[2,4,4],[2,4,4]]
def pairs : List (List Nat) := [[1,0,0,1],[0,0,0,2],[0,0,0,2],[1,2,2,4]]

def masksOf (odd : Bool) (a : List (List Nat)) : List Nat :=
  a.zipIdx.flatMap fun (r,i) => r.zipIdx.flatMap fun (w,j) =>
    List.replicate w (mask odd i + 8 * mask odd j)

def law : List Nat := masksOf true singles ++ masksOf false pairs

def ordered (l : List Nat) : List Nat := (List.range 64).map (fun m => l.count m)

/-- Permute the six ports of the two triples. -/
def relabel (p : List Nat) (m : Nat) : Nat :=
  (p.zipIdx.map fun (i,j) => bit m i * 2^j).sum

def gens : List (List Nat) :=
 [[3,1,2,0,4,5],  -- swap the marks
  [0,2,1,3,4,5],  -- swap unmarked ports in the first triple
  [0,1,2,3,5,4],  -- swap unmarked ports in the second triple
  [3,4,5,0,1,2]]  -- exchange triples

theorem invariant :
    law.length = 45 ∧ gens.all (fun p => ordered (law.map (relabel p)) == ordered law) = true := by
  decide +kernel

def corner (k i : Nat) (rs : List Nat) : List Nat :=
  let j := (i+1)%3
  rs.zipIdx.map fun (r,t) =>
    mask (t<30) (digit r i) + 8 * mask (t<30) (mark (j<k) (digit r j))

def balanced (rs : List Nat) : Bool := rs.zipIdx.all fun (r,t) =>
  triple.all fun i =>
    let a := digit r i
    let m := mask (t<30) a
    a < (if t<30 then 3 else 4) && m < 8 &&
    card m % 2 == (if t<30 then 1 else 0)

def column (rs : List Nat) (i : Nat) : List Nat :=
  rs.zipIdx.map fun (r,t) => mask (t<30) (digit r i)

/-- Use the first, second and third ports cyclically for blank masks.
    These tests check the exact total *after* these doublings. -/
def loads (ms : List Nat) : Bool :=
  let cnt := ms.count 0
  cnt == 9 && triple.all (fun j => (ms.map (fun m => bit m j)).sum + 2 * (cnt/3) == 20)

def valid (k : Nat) (rs : List Nat) : Bool :=
  rs.length == 45 && balanced rs &&
    triple.all (fun i => loads (column rs i) && ordered (corner k i rs) == ordered law)

theorem finiteCertificate :
    tables.length = 4 ∧ tables.zipIdx.all (fun (rs,k) => valid k rs) = true := by
  decide +kernel

#print axioms invariant
#print axioms finiteCertificate
end Third
