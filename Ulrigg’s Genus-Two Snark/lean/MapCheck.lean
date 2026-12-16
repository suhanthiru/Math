import Std

/- Finite combinatorial maps.  Every label is zero based.  The embedding
   predicate works with directed polygons, with a fixed convention for turns. -/
namespace Snark
abbrev Row := List Nat
abbrev Rotation := List Row
abbrev Edge := Nat × Nat

def edge (x y : Nat) : Edge := (min x y, max x y)

def nexts (a : Row) := a.drop 1 ++ a.take 1

def darts (a : Row) : List Edge := a.zip (nexts a)

def undirected (a : Row) : List Edge := (darts a).map fun p => edge p.1 p.2

def graphDarts (r : Rotation) : List Edge :=
  r.zipIdx.flatMap (fun (a, x) => a.map (fun y => (x,y)))

def row (r : Rotation) (x : Nat) := r[x]?.getD []

def bit (i : Nat) : Nat := 1 <<< i

def bits (s : Row) := s.foldl (fun z x => z ||| bit x) 0

def edgeBits (n : Nat) (ds : List Edge) :=
  ds.foldl (fun z e => z ||| bit (e.1*n + e.2)) 0

def spread (g : List (Nat × Nat)) (s : Nat) : Nat :=
  g.foldl (fun t (neighbors,x) => if (s &&& bit x) == 0 then t else t ||| neighbors) s

def connected (r : Rotation) : Bool :=
  let goal := bit r.length - 1
  let g := (r.map bits).zipIdx
  ((List.range r.length).foldl (fun s _ => if s == goal then s else spread g s) 1) == goal

def goodGraph (r : Rotation) (cubic : Bool) : Bool :=
  r.length > 0 && connected r &&
  r.zipIdx.all fun (a,x) =>
    (a.length == 3 || (!cubic && a.length == 4)) && decide a.Nodup &&
    a.all fun y => y != x && y < r.length && (row r y).contains x

def polygon (r : Rotation) (a : Row) : Bool :=
  3 ≤ a.length && decide a.Nodup &&
  ((darts a).zip (nexts (nexts a))).all fun ((x,y),z) =>
    (darts (row r y)).contains (x,z)

def removeOne (x : Nat) := x &&& (x-1)

def meet (full : Bool) (s t : Nat × Nat) : Bool :=
  let es := s.1 &&& t.1
  let vs := s.2 &&& t.2
  removeOne es == 0 &&
    (!full || if es == 0 then removeOne vs == 0
              else removeOne vs != 0 && removeOne (removeOne vs) == 0)

def pairTest (full : Bool) : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => (rest.all (meet full a)) && pairTest full rest

def pairs (n : Nat) (full : Bool) (fs : List Row) :=
  pairTest full (fs.map fun f => (edgeBits n (undirected f), bits f))

def validMap (r : Rotation) (fs : List Row) (g : Nat) (full : Bool) : Bool :=
  let ds := graphDarts r
  let used := fs.flatMap darts
  goodGraph r full && fs.all (polygon r) &&
  used.length == ds.length && edgeBits r.length used == edgeBits r.length ds &&
  2 * (r.length + fs.length + 2*g) == ds.length + 4 &&
  pairs r.length full fs

def clean (fs : List Row) (z : Nat) : Bool :=
  let ff := fs.filter (·.contains z)
  ff.length == 4 && pairs (z+1) true ff

/- No 3-edge-coloring. An assignment on unordered pairs, with no assumptions on
   unused pairs. Colorings of a cubic row must give three different colors. -/
inductive Color where
  | red | green | blue
  deriving DecidableEq, Repr, Hashable
open Color
abbrev Coloring := Edge → Color
 

def incident (r : Rotation) : List (List Edge) :=
  r.zipIdx.map fun (a,x) => a.map (edge x)

def proper (c : Coloring) (a : List Edge) : Prop :=
  ∃ x y z, a.map c = [x,y,z] ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z

def Tait (r : Rotation) : Prop :=
  ∃ c : Coloring, ∀ a ∈ incident r, proper c a

def palette : List (List Color) :=
  [[red,green,blue],[red,blue,green],[green,red,blue],
   [green,blue,red],[blue,red,green],[blue,green,red]]

theorem colors_at_vertex {c : Coloring} {a : List Edge} (h : proper c a) :
    a.map c ∈ palette := by
  obtain ⟨x,y,z,e,h1,h2,h3⟩ := h
  rw [e]
  cases x <;> cases y <;> cases z <;> first | contradiction | decide

/- See Palette.lean for the verified elimination of colors. -/

end Snark
