/- Standalone Lean replay of a decompressed JSON certificate.
   The verified kernel in Kernel.lean checks the arithmetic and RUP sequence.
   Input construction and the mathematical justification of the contextual
   facts and allocation clauses are separate from that soundness theorem. -/
import Kernel
open Lean Ten

namespace Replay

abbrev Read := Except String
abbrev Mask := Nat
structure State where
  x : Array Mask
  tags : Array Nat
  order : Nat
  prior : Bool

def ensure (b : Bool) (msg : String) : Read Unit :=
  if b then .ok () else .error msg

def digit (c : Char) : Nat := c.toNat - '0'.toNat
def hexDigit (c : Char) : Nat :=
  if '1' ≤ c && c ≤ '9' then digit c
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat) else 16

def N := [0,1,2,3]
def goods := (List.range 10).map fun j => 2^j
def items (b : Mask) := goods.filter fun j => (b &&& j) != 0
def pop (b : Mask) : Nat := (items b).length
def ords : Array (Array Nat) := Id.run do
  let mut os := #[]
  for a in N do for b in N do for c in N do for d in N do
    if [a,b,c,d].eraseDups.length == 4 then os := os.push #[a,b,c,d]
  return os
def gates := (List.range 24).map fun i => Int.ofNat i + 2

/- Use base-four counters for both size and mark vectors. Rather than
   normalizing by a set of rotations, discard any nonminimal rotation
   at generation time. Sort the complementary (at most two) vertices. -/
def patternKey (s t : Array Nat) (d : Nat) : Nat := Id.run do
  let mut key := 0
  for k in [:t.size] do
    let j := (d+k) % t.size
    key := 100*key + 10*s[j]! + t[j]!
  return key

def inventory : Nat × List String := Id.run do
  let mut count := 0
  let mut left := []
  for a in [:256] do
    let sz := N.map fun k => 1 + a / 4^k % 4
    if sz.foldl (·+·) 0 != 9 || (sz.filter (· == 1)).length > 1 then continue
    let s := sz.toArray
    for n in [2:5] do
      if n == 2 && s[2]! > s[3]! then continue
      let cyc := List.range n
      for b in [:(4^n)] do
        let tags := cyc.map fun j => b / 4^j % 4
        let t := tags.toArray
        if (tags.filter (· > 0)).length < 2 || cyc.any (fun j => t[j]! ≥ s[j]!) then continue
        if cyc.any (fun d => patternKey s t d < patternKey s t 0) then continue
        count := count + 1
        let mut cost := 0
        for j in cyc do
          let i := (j+n-1)%n
          if t[j]! > 0 && (t[i]! == 0 || s[i]! != t[i]!+1 || t[j]! != 1) then
            cost := cost+1
        if cost ≥ 2 then
          let off := String.mk (List.replicate (4-n) 'x')
          let code := "T" ++ String.join (sz.map toString) ++ "s" ++
                      String.join (tags.map toString) ++ off
          left := code :: left
  return (count,left)

def state (code : String) (o r : Nat) : Read State := do
  let cs := code.toList.toArray
  ensure (cs.size == 10 && cs[0]! == 'T' && cs[5]! == 's') "invalid case identifier"
  ensure (o ≤ 4 && (r == 2 || r == 7)) "invalid role or priority"
  let mut offset := 0
  let mut xs := #[]
  let mut tags := #[]
  for j in N do
    let a := digit cs[j+1]!
    ensure (a ≥ 1 && a ≤ 4) "bad old bundle"
    xs := xs.push ((2^a - 1) * 2^offset)
    offset := offset+a
    let t := cs[j+6]!
    if t != 'x' then
      ensure (tags.size == j && t.toNat ≥ 48 && digit t < a) "bad cycle label"
      tags := tags.push (digit t)
  ensure (offset == 9 && (tags.toList.filter (· != 0)).length ≥ 2) "old inventory"
  return ⟨xs,tags,o,r == 7⟩

def norm (c : Clause) : Clause := (c.filter (· != -1)).eraseDups

def cmp (i : Nat) (a b : Mask) : Int :=
  let u := a - (a &&& b)
  let v := b - (a &&& b)
  let sign : Int := if u > v then 1 else -1
  if u == v then -1
  else if u == 0 || v == 0 then sign
  else sign * Int.ofNat (((i+1)*1024 + max u v)*1024 + min u v)

def context (s : State) : List Clause := Id.run do
  let x := s.x
  let n := s.tags.size
  let env := fun i j : Nat => cmp i x[j]! x[i]!
  let mut db : List Clause := []
  if s.prior then
    db := gates :: db
    for k in [:24] do
      let i := ords[k]![0]!
      for g in items (1023-x[i]!) do db := [-Int.ofNat (k+2),cmp i x[i]! g] :: db
  for j in N do
    let b := x[j]!
    let mut row := if s.order == 4 then j else s.order
    if j < n then
      let r := s.tags[j]!
      let p := (j+n-1)%n
      if r == 0 then db := [env p j] :: db
      else
        row := p
        let head := ((items b).take r).foldl (·+·) 512
        db := [cmp p head x[p]!] :: [cmp j b head] :: db
        for i in N do
          if i != j then db := [cmp i x[i]! b] :: db
        for t in [:512] do
          if t &&& b == t && pop t < r then
            for i in N do db := [cmp i x[i]! (512+t)] :: db
    for g in items b do
      for h in items b do
        if g < h then db := [cmp row g h] :: db
      for i in N do
        if i != j then db := [cmp i x[i]! (b-g)] :: db
    db := [cmp j b 512] :: db
    if pop b == 1 then db := ((N.filter (· != j)).map (fun i => env i j)) :: db

  for seq in ords do
    let a := seq[0]!
    let b := seq[1]!
    let c := seq[2]!
    let d := seq[3]!
    db := [-env a b,-env b a] :: [-env a b,-env b c,-env c a] ::
          [-env a b,-env b c,-env c d,-env d a] :: db
    if a < b && b < c then
      for i in N do for j in N do for k in N do
        if i != a && j != b && k != c then
          db := [-env i a,-env j b,-env k c] :: db
    for size in [1:5] do
      let hit := seq.toList.take size
      let root := x[a]!
      for p in [:(if size > 2 then 2 else 1)] do
        for q in [:(if size > 3 then 3 else 1)] do
          let mut nonTree : Clause := []
          if size ≥ 2 then nonTree := [-env a b]
          if size ≥ 3 then nonTree := -env seq[p]! c :: nonTree
          if size ≥ 4 then nonTree := -env seq[q]! d :: nonTree
          let mut avoid := nonTree
          for i in N do
            if hit.contains i then
              if pop root > 1 then
                for g in items root do
                  db := (cmp i x[i]! (512+g) :: nonTree) :: db
            else
              for g in items (root+512) do avoid := cmp i (root+512-g) x[i]! :: avoid
          db := avoid :: db
  return db.map norm

def menu (s : State) (word : String) (gate : Nat) : Read Clause := do
  let cs := word.toList.toArray
  ensure (cs.size == 10 || cs.size == 11) "ownership string"
  let mut y := #[0,0,0,0]
  let mut complete := true
  for j in [:10] do
    let a := cs[j]!
    ensure (a.toNat ≥ 48 && a.toNat ≤ 52) "owner"
    let i := digit a
    if i == 4 then complete := false
    else y := y.set! i (y[i]!+2^j)
  ensure (y.all (· != 0)) "empty competing bundle"
  let x := s.x
  let mut lits : Clause := []
  if !complete then
    ensure (x != y) "unchanged"
    if s.prior then
      ensure (gate ≥ 2 && gate < 26) "priority gate"
      lits := [-Int.ofNat gate]
      for i in ords[gate-2]! do
        if x[i]! != y[i]! then
          lits := cmp i x[i]! y[i]! :: lits
          break
    else
      ensure (gate == 0) "unexpected priority"
      for i in N do
        if x[i]! != y[i]! then lits := cmp i x[i]! y[i]! :: lits
  else ensure (gate == 0) "unexpected priority"
  let mask := if cs.size == 11 then hexDigit cs[10]! else 0
  ensure (mask < 16) "projection mask"
  for i in N do
    let useOld := mask.testBit i
    if useOld then
      ensure (x[i]! != y[i]!) "bad floor"
      lits := cmp i x[i]! y[i]! :: lits
    let u := if useOld then x[i]! else y[i]!
    for j in N do
      if j != i then
        for g in items y[j]! do lits := cmp i (y[j]!-g) u :: lits
  return norm lits

def eqClause (a b : Clause) : Bool := a.length == b.length && a.all (fun z => b.contains z)
def literals (j : Json) : Read Clause := do
  let xs ← (← j.getArr?).toList.mapM Json.getInt?
  ensure (xs.all (fun l => l.natAbs > 1)) "invalid literal"
  return xs
def readLine (s : State) (facts : List Clause) (j : Json) : Read Step := do
  let ar ← j.getArr?
  ensure (ar.size ≥ 2 && ar.size ≤ 3) "proof record"
  match ← ar[0]!.getStr? with
  | "F" =>
    let c ← literals ar[1]!
    ensure (ar.size == 2 && c.eraseDups.length == c.length && facts.any (eqClause c)) "bad fact"
    return .given c
  | "M" =>
    ensure (ar.size == 3) "menu"
    return .given (← menu s (← ar[1]!.getStr?) (← ar[2]!.getNat?))
  | "A" =>
    let xs ← literals ar[1]!
    let w ← if ar.size == 2 then pure (List.replicate xs.length (1:Int))
            else (← ar[2]!.getArr?).toList.mapM Json.getInt?
    ensure (w.length == xs.length) "weights"
    return .dual (xs.zip w)
  | "R" =>
    ensure (ar.size == 3) "proof step"
    return .derived (← literals ar[1]!) (← (← ar[2]!.getArr?).toList.mapM Json.getNat?)
  | _ => throw "unknown proof record"

def replay (j : Json) : Read (String × Nat) := do
  let code ← (← j.getObjVal? "case").getStr?
  let s ← state code (← (← j.getObjVal? "order").getNat?) (← (← j.getObjVal? "rule").getNat?)
  let facts := context s
  let ar ← (← j.getObjVal? "lines").getArr?
  let mut steps : List Step := []
  for r in ar do steps := (← readLine s facts r) :: steps
  ensure (Ten.accepts steps.reverse #[]) "rejected by kernel"
  return (code,ar.size)

end Replay

def main (args : List String) : IO UInt32 := do
  let (count,keys) := Replay.inventory
  if count != 142 || keys.length != 87 || keys.eraseDups.length != 87 then
    throw (IO.userError s!"bad inventory {count}, {keys.length}")
  if args == ["--list"] then
    for k in keys do IO.println k
    return 0
  let checkAll := args.head? == some "--all"
  let files := if checkAll then args.drop 1 else args
  if files.isEmpty then throw (IO.userError "expected one or more uncompressed proof files")
  let mut missing := keys
  let mut total := 0
  for f in files do
    let s ← IO.FS.readFile f
    match (Json.parse s >>= Replay.replay) with
    | .ok (code,n) =>
      if !missing.contains code then throw (IO.userError s!"unknown or duplicate case {code}")
      missing := missing.erase code
      total := total + n
      IO.println s!"PASS {code} {n}"
    | .error e => throw (IO.userError s!"{f}: {e}")
  IO.println s!"Passed {87-missing.length} of 87 residual cases from {count} patterns, {total} steps"
  if checkAll && !missing.isEmpty then throw (IO.userError s!"missing {missing.length} cases")
  return 0
