import Std
/-!
Eleven-row polynomial certificate for the prescribed star, t = h - 6.
A row is a class in {0,1,2}, a base-ten code for k,a,b,c,d,X,Y,R
and four coefficients in increasing powers of t. Path zero denotes a gap.
-/
namespace Weights
set_option maxRecDepth 30000
set_option maxHeartbeats 22000000

abbrev Row := Nat × Nat × List Nat
def table : List Row := [
  (0, 110112,[1032,0,0,0]),
  (0,1001121,[2580,956,88,0]),
  (0,1010211,[1548,764,138,9]),
  (0,10011101,[15480,8316,1484,88]),
  (0,11100110,[0,652,122,7]),
  (1,111111,[0,240,88,8]),
  (1,10001212,[7740,4088,718,42]),
  (1,10010122,[2580,1016,110,2]),
  (2,11112,[0,472,56,1]),
  (2,10101011,[9288,4512,728,39]),
  (2,11001110,[6192,3032,590,38])]
def star : List (List Nat) :=
  [[0,0,1,1,0],[0,1,0,0,1],[2,0,0,2,0]]
def links : List (Nat × Nat) :=
  [(0,1),(0,2),(0,4),(0,5),(0,6),(3,6),(1,6),(2,5),(1,3),(2,4),
    (1,2),(3,4),(5,6)]

def val (p : List Nat) (j : Nat) : Nat := p[j]?.getD 0
def d (row : Row) (j : Nat) := row.2.1 / 10^(7-j) % 10

def test (r : Row) : Bool :=
  let weights := star[r.1]?.getD [] ++ (List.range 8).map (d r)
  let graph := links.zip weights
  let even := (List.range 7).all fun i =>
    let incident := graph.filter fun ((a,b),_) => a == i || b == i
    (incident.map Prod.snd).sum % 2 == 0
  let support := graph.filter fun (_,w) => w > 0
  let reach := (List.range 6).foldl (fun (v : List Nat) _ =>
      (List.range 7).filter fun i => v.contains i || support.any fun ((a,b),_) =>
        (a == i && v.contains b) || (b == i && v.contains a)) [0]
  r.1 < 3 && r.2.2.length == 4 && weights.length == 13 &&
    weights.all (· ≤ 2) && even && reach.length == 7

def D := [5160,2672,458,26]
def N := [5160,2702,469,27]
def times (p : List Nat) (a b j : Nat) :=
  a * val p j + if j == 0 then 0 else b * val p (j-1)
def mass : Bool :=
  (List.range 4).all fun j =>
    val D j == times [30,11,1] 172 26 j &&
    val N j == times [30,11,1] 172 27 j &&
    (List.range 3).all fun i =>
      ((table.filter fun r => r.1 == i).map fun r => val r.2.2 j).sum ==
        val D j * val [4,2,3] i
def light : Bool :=
  (List.range 4).all fun j => (List.range 5).all fun i =>
    (table.map fun r => d r i * val r.2.2 j).sum ==
      val N j * val [8,2,2,4,8] i
def segments : Bool :=
  (List.range 5).all fun j => (List.range 3).all fun i =>
    (table.map fun r =>
      let q := d r (5+i)
      if q == 0 then times r.2.2 10 2 j else times r.2.2 (6*q) q j).sum ==
      12 * times N 6 1 j

theorem supports : table.all test = true := by decide +kernel
theorem sums : mass = true ∧ light = true ∧ segments = true := by decide +kernel
#print axioms supports
#print axioms sums
end Weights
