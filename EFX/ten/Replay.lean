/- Standalone Lean replay of a decompressed JSON certificate.
   The verified kernel in Kernel.lean checks the arithmetic and RUP sequence.
   Document.lean proves the checker sound for typed inequalities and assignments.
   The contextual facts and the general case reduction are justified on paper. -/
import Document
open Lean Ten Ten.Semantics

namespace Replay

abbrev Read := Except String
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

def gates := (List.range 24).map fun i => Relation.order i true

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

def context (s : State) : Assumptions := Id.run do
  let x := s.x
  let n := s.tags.size
  let cmp := Relation.gt
  let env := fun i j : Nat => cmp i x[j]! x[i]!
  let rev := fun i j : Nat => cmp i x[i]! x[j]!
  let mut db : Assumptions := []
  if s.prior then
    db := gates :: db
    for k in [:24] do
      let i := ords[k]![0]!
      for g in items (1023-x[i]!) do db := [.order k false,cmp i x[i]! g] :: db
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
    db := [rev a b,rev b a] :: [rev a b,rev b c,rev c a] ::
          [rev a b,rev b c,rev c d,rev d a] :: db
    if a < b && b < c then
      for i in N do for j in N do for k in N do
        if i != a && j != b && k != c then
          db := [rev i a,rev j b,rev k c] :: db
    for size in [1:5] do
      let hit := seq.toList.take size
      let root := x[a]!
      for p in [:(if size > 2 then 2 else 1)] do
        for q in [:(if size > 3 then 3 else 1)] do
          let mut nonTree : List Relation := []
          if size ≥ 2 then nonTree := [rev a b]
          if size ≥ 3 then nonTree := rev seq[p]! c :: nonTree
          if size ≥ 4 then nonTree := rev seq[q]! d :: nonTree
          let mut avoid := nonTree
          for i in N do
            if hit.contains i then
              if pop root > 1 then
                for g in items root do
                  db := (cmp i x[i]! (512+g) :: nonTree) :: db
            else
              for g in items (root+512) do avoid := cmp i (root+512-g) x[i]! :: avoid
          db := avoid :: db
  return db

def menu (s : State) (word : String) (gate : Nat) : Read Bid := do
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
  if !complete && s.prior then ensure (gate ≥ 2 && gate < 26) "priority gate"
  else ensure (gate == 0) "unexpected priority"
  let mask := if cs.size == 11 then hexDigit cs[10]! else 0
  ensure (mask < 16) "projection mask"
  let b : Bid := ⟨fun i => y[i]!,mask,gate⟩
  return b

def eqClause (a b : Clause) : Bool := a.length == b.length && a.all (fun z => b.contains z)
def literals (j : Json) : Read Clause := do
  let xs ← (← j.getArr?).toList.mapM Json.getInt?
  ensure (xs.all (fun l => l.natAbs > 1)) "invalid literal"
  return xs
def readLine (s : State) (facts : List Clause) (j : Json) : Read Line := do
  let ar ← j.getArr?
  ensure (ar.size ≥ 2 && ar.size ≤ 3) "proof record"
  match ← ar[0]!.getStr? with
  | "F" =>
    let c ← literals ar[1]!
    ensure (ar.size == 2 && c.eraseDups.length == c.length) "malformed fact"
    match facts.find? (eqClause c) with
    | none => throw "bad fact"
    | some q => return .fact q
  | "M" =>
    ensure (ar.size == 3) "menu"
    return .bid (← menu s (← ar[1]!.getStr?) (← ar[2]!.getNat?))
  | "A" =>
    let xs ← literals ar[1]!
    let w ← if ar.size == 2 then pure (List.replicate xs.length (1:Int))
            else (← ar[2]!.getArr?).toList.mapM Json.getInt?
    ensure (w.length == xs.length) "weights"
    return .sum (xs.zip w)
  | "R" =>
    ensure (ar.size == 3) "proof step"
    return .infer (← literals ar[1]!) (← (← ar[2]!.getArr?).toList.mapM Json.getNat?)
  | _ => throw "unknown proof record"

def replay (j : Json) : Read (String × Nat) := do
  let code ← (← j.getObjVal? "case").getStr?
  let s ← state code (← (← j.getObjVal? "order").getNat?) (← (← j.getObjVal? "rule").getNat?)
  let assumptions := context s
  let facts := assumptions.map encodeRow
  let ar ← (← j.getObjVal? "lines").getArr?
  let mut steps : List Line := []
  for r in ar do steps := (← readLine s facts r) :: steps
  ensure (acceptsFile (fun i => s.x[i]!) assumptions steps.reverse) "rejected by kernel"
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
