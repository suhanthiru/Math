import Packing.Dense

namespace Packing.Dense

/-- Entries are indexed from one, with zero denoting an absent link. -/
def table : List (Nat × Word) := [
  (5,[1,0,2,5,3]),
  (5,[1,3,5,2,4]),
  (7,[1,3,5,2,6]),
  (7,[1,3,6,2,4]),
  (7,[1,3,6,2,5]),
  (9,[1,4,8,2,6]),
  (7,[1,0,3,6,0,2,5]),
  (7,[1,0,3,6,2,7,5]),
  (7,[1,3,5,2,7,4,6]),
  (7,[1,3,5,7,2,4,6]),
  (9,[1,3,5,8,2,4,7]),
  (9,[1,3,6,8,2,4,7]),
  (9,[1,3,5,8,2,6,9,4,7]),
  (9,[1,3,6,8,2,5,9,4,7]),
  (9,[1,3,7,9,4,6,2,8,5]),
  (11,[1,4,7,10,2,5,8,11,3,6,9])]

def transform (m : Nat) (p : Word) (i : Nat) (a b : Bool) : Word :=
  let n := p.length
  let y := p[i]?.getD 0
  (List.range n).map fun j =>
    let k := if a then (i+j)%n else (i+n-j)%n
    let z := p[k]?.getD 0
    if z == 0 then 0 else 1 + (if b then m+z-y else m+y-z) % m

def transpose (p : Word) : Word :=
  (List.range p.length).map fun j =>
    let k := p.idxOf (j+1)
    if k == p.length then 0 else k+1

def images (m : Nat) (p : Word) : List Word :=
  (List.range p.length).flatMap fun i =>
    if p[i]?.getD 0 == 0 then [] else
    [true,false].flatMap fun a =>
      [true,false].flatMap fun b =>
        let q := transform m p i a b
        if m == p.length then [q, transpose q] else [q]

def orbitWords (n m : Nat) : List Word :=
  table.flatMap fun (l,p) =>
    if l == m && p.length == n then images m p else []

def pass (n m : Nat) : Bool :=
  search m (fun w => (orbitWords n m).contains w) (n-1) [1]

def sizes : List (Nat × Nat) :=
  [(5,5),(5,7),(5,9),(5,11),(7,7),(7,9),(7,11),(9,9),(9,11),(11,11)]

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384

theorem exhaustive : (sizes.all fun p => pass p.1 p.2) = true := by decide +kernel

/-- Every completed admissible word belongs to the orbit of a printed row.
This uses kernel reduction, not native_decide or an external list of leaves. -/
theorem classification {n m : Nat} (bounds : (n,m) ∈ sizes) {r : Word}
    (stuck : Extends m (n-1) [1] r) : r.reverse ∈ orbitWords n m := by
  have h : pass n m = true := List.all_eq_true.mp exhaustive (n,m) bounds
  have h' := search_complete (accept := fun w => (orbitWords n m).contains w) stuck h
  exact List.contains_iff_mem.mp h'

#print axioms classification
end Packing.Dense
