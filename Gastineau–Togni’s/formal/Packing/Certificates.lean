import Packing.Data
import Packing.Orbits
/-!
All local witnesses are checked on edge lists. Vertices 0..n-1 and n..n+m-1
carry the two polygons, with slot entries shifted up by one. A missing port
edge is a constraint on the incident colors. No solver is called by Lean.
-/
namespace Packing.Local
open Packing.Dense

def edge (i j : Nat) : Edge := if i ≤ j then (i,j) else (j,i)
def ends (e : Edge) : List Nat := [e.1,e.2]
def touches (e : Edge) (v : Nat) : Bool := e.1 == v || e.2 == v
def polygon (n s : Nat) : Graph :=
  (List.range n).map fun i => edge (s+i) (s+(i+1)%n)
def base (m : Nat) (w : Word) : Graph :=
  polygon w.length 0 ++ polygon m w.length ++
    w.zipIdx.filterMap fun (x,i) =>
      if x == 0 then none else some (i,w.length+x-1)
def unused (n : Nat) (g : Graph) : List Nat :=
  (List.range n).filter fun v => (g.filter (fun e => touches e v)).length == 2

/-- Candidate chords are all pairs of unused slots of a single polygon. -/
def candidates (n : Nat) (vs : List Nat) : Graph :=
  vs.flatMap fun i => vs.filterMap fun j =>
    if i < j ∧ (i < n ↔ j < n) then some (i,j) else none

def disjoint (e f : Edge) : Bool :=
  !(touches f e.1 || touches f e.2)
def matchings : Graph → List Graph
  | [] => [[]]
  | e :: es =>
    let tail := matchings es
    tail ++ (tail.filter (fun g => g.all (disjoint e))).map (e :: ·)

/-- Two vertices are different and nonadjacent. -/
def far2 (g : Graph) (u v : Nat) : Bool := u != v && !g.contains (edge u v)

/-- No path of zero, one, or two steps between the two vertices. -/
def far3 (g : Graph) (u v : Nat) : Bool :=
  far2 g u v && g.all fun e =>
    !touches e u || (ends e).all fun z => far2 g z v

def pairOK (g : Graph) (a b : Edge × Nat) : Bool :=
  if a.2 != b.2 then true
  else if a.2 == 3 then (ends a.1).all fun u => (ends b.1).all fun v => far3 g u v
  else disjoint a.1 b.1

def checkPairs (g : Graph) : List (Edge × Nat) → Bool
  | [] => true
  | a :: rest => rest.all (pairOK g a) && checkPairs g rest

def packing (g : Graph) (c : List Nat) : Bool :=
  g.length == c.length && c.count 3 ≤ 2 && c.all (· ≤ 3) && checkPairs g (g.zip c)

/-- Colors forced on the missing stubs in increasing order of vertex. -/
def boundary (g : Graph) (c vs : List Nat) (different : Bool) : Bool :=
  vs.zipIdx.all fun (v,i) => (g.zip c).all fun (e,a) =>
    !touches e v || a != (if different then i else 0)

def buffer (g : Graph) (c vs : List Nat) : Bool :=
  (g.zip c).all fun (e,a) => a != 3 ||
    (ends e).all fun i => vs.all fun v => far2 g i v

def P : Graph := base 5 [1,3,5,2,4]
def place {α} (le : α → α → Bool) (a : α) : List α → List α
  | [] => [a]
  | b :: l => if le a b then a :: b :: l else b :: place le a l
def sortNat (l : List Nat) := l.foldr (place fun x y => decide (x ≤ y)) []
def sortEdges (g : Graph) : Graph := g.foldr (place fun e f =>
  e.1 < f.1 || (e.1 == f.1 && e.2 ≤ f.2)) []

def expand (g : Graph) (n x : Nat) : Graph :=
  let nb := sortNat ((g.filter (fun e => touches e x)).map fun e => e.1+e.2-x)
  let outer := (nb.zip [x,n,n+1]).map fun (u,v) => edge u v
  sortEdges (g.filter (fun e => !touches e x) ++ outer ++ [(x,n),(x,n+1),(n,n+1)])

def T := expand P 10 0
def iso (n : Nat) (g h : Graph) (p : List Nat) : Bool :=
  sortNat p == List.range n &&
    sortEdges (g.map fun e => edge p[e.1]! p[e.2]!) == sortEdges h

/-- Spokes not present in g have a common ordinary color 0, except in the
two-terminal reduction where the prescribed colors are 0 and 1. -/
def validAction (n : Nat) (g : Graph) (act : Action) (c : List Nat) : Bool :=
  let vs := unused n g
  match act with
  | .reduce => vs.length == 2 && c.count 3 == 1 && packing g c &&
               boundary g c vs true && buffer g c vs
  | .ordinary => !(c.contains 3) && packing g c && boundary g c vs false
  | .pack => packing g c && boundary g c vs false
  | .P => n == 10 && iso n g P c
  | .T => n == 12 && iso n g T c

def supplies (m : Nat) (w : Word) (ch : Graph) (entry : Entry) : Bool :=
  let (extra,a,c) := entry
  let g := base m w ++ ch
  let n := w.length + m
  if extra == ch then validAction n g a c
  else extra.isEmpty && a == .ordinary &&
       validAction n g .ordinary (c ++ List.replicate ch.length 0)

def variants (m : Nat) (w : Word) : List Graph :=
  matchings (candidates w.length (unused (w.length+m) (base m w)))

def verified (mw : Nat × Word) (entries : List Entry) : Bool :=
  (variants mw.1 mw.2).all fun ch => entries.any (supplies mw.1 mw.2 ch)

set_option maxHeartbeats 100000000
set_option maxRecDepth 16384

theorem everyRow : (table.all fun r => witnesses.any (verified r)) = true := by
  decide +kernel

theorem localCoverage {m : Nat} {w : Word} (inTable : (m,w) ∈ table)
    {ch : Graph} (available : ch ∈ variants m w) :
    ∃ entry, supplies m w ch entry = true := by
  obtain ⟨entries,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp everyRow _ inTable)
  obtain ⟨entry,_,he⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok _ available)
  exact ⟨entry,he⟩

theorem expandedTietze : ((List.range 12).all fun i =>
    expansions.any fun c => packing (expand T 12 i) c && c.count 3 == 2) = true := by
  decide +kernel

#print axioms localCoverage
#print axioms expandedTietze
end Packing.Local
