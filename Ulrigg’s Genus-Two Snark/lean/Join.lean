import Witness

/- Concrete gluing. Site numbers are the final rows of the core and arm.
   Neighbor lists of an assembled rotation can start in any cyclic position. -/
open Snark Witness
namespace Join

set_option maxHeartbeats 32000000
set_option maxRecDepth 20000

def entry (p : Row) (i : Nat) := p[i]?.getD 1000

def perm (n : Nat) (p : Row) : Bool :=
  p.length == n && p.all (· < n) && decide p.Nodup

def relabel (r : Rotation) (p : Row) : Rotation :=
  (List.range r.length).map fun v =>
    (row r (p.idxOf v)).map (entry p)

def cyclic (a b : Row) : Bool :=
  a.length == b.length &&
  (List.range a.length).any (fun i => a.drop i ++ a.take i == b)

def sameRot (r s : Rotation) : Bool :=
  r.length == s.length && (r.zip s).all fun (a,b) => cyclic a b

def sameGraph (r s : Rotation) : Bool :=
  r.length == s.length && (r.zip s).all fun (a,b) =>
    a.length == b.length && decide a.Nodup && b.all (a.contains ·) && decide b.Nodup

/-- Split each site into an adjacent pair. Even and odd positions are
    opposite, including on edges joining one site to another. -/
def split (r : Rotation) (m : Nat) : Rotation :=
  let endpt (v u : Nat) :=
    if v < m then v else m + 2*(v-m) + (row r v).idxOf u % 2
  (List.range m).map (fun u => (row r u).map fun v => endpt v u) ++
  (List.range (r.length-m)).flatMap fun k =>
    let u := m+k
    let a := (row r u).map (fun v => endpt v u)
    [[entry a 0,entry a 2,m+2*k+1],[entry a 1,entry a 3,m+2*k]]

/-- Recover the two original edges of the arm by pairing opposite ports. -/
def smooth (arm : Rotation) : Rotation :=
  let n := arm.length-1
  let port := row arm n
  (List.range n).map (fun v => (row arm v).map fun u =>
    if u == n then entry port ((port.idxOf v + 2) % 4) else u)

def assembled (core arm : Rotation) (m : Nat) (attach : Row) : Rotation :=
  let n := arm.length-1
  let endpt (v u : Nat) := if v < m then v
    else m + n*(v-m) + entry attach ((row core v).idxOf u)
  (List.range m).map (fun u => (row core u).map fun v => endpt v u) ++
  (List.range (core.length-m)).flatMap fun k =>
    (List.range n).map fun j =>
      (row arm j).map fun u =>
        if u == n then endpt (entry (row core (m+k)) (attach.idxOf j)) (m+k)
        else m+n*k+u

def gluing (y s core arm result : Rotation) (m : Nat)
    (py ps ports : Row) : Bool :=
  perm y.length py && perm s.length ps &&
  goodGraph y true && goodGraph s true &&
  goodGraph core false && goodGraph arm false &&
  (core.drop m).all (·.length == 4) &&
  (core.take m).all (·.length == 3) &&
  (arm.take s.length).all (·.length == 3) &&
  arm.length == s.length+1 && ports.length == 4 &&
  sameGraph (relabel (split core m) py) y &&
  sameGraph (smooth arm) (relabel s ps) &&
  cyclic (row arm s.length).reverse ports &&
  sameRot (assembled core arm m ports) result

def corePerm : Row := [0,2,3,14,6,7,15,1,8,9,4,5,10,11,12,13]
def bLabels : Row := [0,7,1,2,10,11,4,5,8,9,12,14,15,17,3,13,6,16]
def pLabels : Row := [0,4,6,8,3,7,2,9,5,1]
def fromSn7 : Row := [7,18,17,5,16,8,15,9,1,6,0,19,13,14,4,11,12,3,2,10,20]
def secondArm := relabel (Arm.map List.reverse) fromSn7

theorem example54 :
    perm 16 corePerm = true ∧
    gluing B Sn7 (relabel Bprime corePerm) Arm G3 14
      bLabels (List.range 20) [17,0,19,1] = true := by
  decide +kernel

theorem example64 :
    perm 21 fromSn7 = true ∧
    gluing P Sn7 Pprime secondArm G64 4
      pLabels (fromSn7.take 20) [3,18,10,7] = true := by
  decide +kernel

#print axioms example54
#print axioms example64
end Join
