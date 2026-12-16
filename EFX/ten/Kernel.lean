/- A small verified kernel for signed integer comparisons and unit traces.
   Lean 4.8.0, standard distribution. The mathematical interpretation of the
   initial graph facts and competitor clauses is a separate obligation. -/
import Lean
namespace Ten

abbrev Clause := List Int
abbrev Model := Int → Prop
def Sat (v : Model) (c : Clause) : Prop := ∃ z, z ∈ c ∧ v z
def Consistent (v : Model) : Prop := ∀ z, v z → ¬ v (-z)
def FalseAt (v : Model) (xs : Clause) : Prop := ∀ z, z ∈ xs → ¬ v z

def openLits (xs c : Clause) : Clause :=
  c.filter fun z => decide (z ∉ xs)

def rup (xs : Clause) : List Clause → Bool
  | [] => false
  | c :: more =>
    match openLits xs c with
    | [] => true
    | [l] => rup ((-l) :: xs) more
    | _ => false

theorem propagate {v : Model} (hv : Consistent v) (premises : List Clause)
    (valid : ∀ c, c ∈ premises → Sat v c)
    (xs : Clause) (allFalse : FalseAt v xs) (ok : rup xs premises = true) : False := by
  induction premises generalizing xs with
  | nil => simp [rup] at ok
  | cons c rest ih =>
    obtain ⟨l,hl,ht⟩ := valid c (by simp)
    have hl' : l ∈ openLits xs c := by
      apply List.mem_filter.mpr
      exact ⟨hl, decide_eq_true (fun h => allFalse l h ht)⟩
    have vr : ∀ d, d ∈ rest → Sat v d := fun d hd => valid d (by simp [hd])
    cases e : openLits xs c with
    | nil => simp [e] at hl'
    | cons z zs =>
      cases zs with
      | nil =>
        have he : l = z := by simpa [e] using hl'
        subst z
        have hnext : FalseAt v ((-l) :: xs) := by
          intro t hm
          rcases List.mem_cons.mp hm with h|h
          · rw [h]; exact hv l ht
          · exact allFalse t h
        exact ih vr _ hnext (by simpa [rup,e] using ok)
      | cons a as => simp [rup,e] at ok

theorem rup_valid {v : Model} (hv : Consistent v) (xs : Clause) (premises : List Clause)
    (valid : ∀ c, c ∈ premises → Sat v c) (ok : rup xs premises = true) :
    Sat v xs := by
  apply Classical.byContradiction
  intro h
  exact propagate hv premises valid xs (fun z hz ht => h ⟨z,hz,ht⟩) ok

/- Each comparison has a positive integer name packed as
   ((agent + 1) * 1024 + larger mask) * 1024 + smaller mask.
   Numerical mask size sets the orientation. Its sign selects the direction. -/
abbrev Term := Int × Int

def wellNamed (z : Int) : Bool :=
  let n := z.natAbs
  let row := n / 1048576
  let a := n / 1024 % 1024
  let b := n % 1024
  decide (1 ≤ row ∧ row ≤ 4 ∧ 0 < b ∧ b < a ∧ (a &&& b) = 0)

def coord (z : Int) (g : Nat) : Int :=
  let n := z.natAbs
  if n / 1048576 != (g/10 + 1) then 0 else
    let sign : Int := if z < 0 then -1 else 1
    if (n/1024).testBit (g%10) then sign
    else if n.testBit (g%10) then -sign else 0

def weighted (p : Int → Int) : List Term → Int
  | [] => 0
  | (z,b) :: ts => b * p z + weighted p ts

def column (ts : List Term) (j : Nat) : Int := weighted (fun z => coord z j) ts

def dot (p u : Nat → Int) : List Nat → Int
  | [] => 0
  | i :: r => p i * u i + dot p u r

def gap (u : Nat → Int) (z : Int) := dot (coord z) u (List.range 40)

theorem distribute (xs : List Nat) (ts : List Term) (u : Nat → Int) :
    weighted (fun z => dot (coord z) u xs) ts = dot (column ts) u xs := by
  induction xs with
  | nil =>
    induction ts with
    | nil => rfl
    | cons a as ih =>
      obtain ⟨z,b⟩ := a
      simp [weighted,dot] at ih ⊢
      exact ih
  | cons j js ih =>
    rw [dot, ← ih]
    clear ih
    unfold column
    induction ts with
    | nil => simp [weighted]
    | cons a as iha =>
      obtain ⟨z,b⟩ := a
      simp only [weighted,dot,Int.mul_add,Int.add_mul,Int.mul_assoc]
      simp only [dot] at iha
      rw [iha]
      omega

theorem nonnegDot {p u : Nat → Int} (xs : List Nat)
    (hp : ∀ i, i ∈ xs → 0 ≤ p i) (hu : ∀ i, 0 ≤ u i) :
    0 ≤ dot p u xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons j js ih =>
    exact Int.add_nonneg (Int.mul_nonneg (hp j (by simp)) (hu j))
      (ih (fun i h => hp i (by simp [h])))

theorem negWeighted {p : Int → Int} (ts : List Term) (hne : ts ≠ [])
    (h : ∀ t, t ∈ ts → 0 < t.2 ∧ p t.1 < 0) : weighted p ts < 0 := by
  induction ts with
  | nil => contradiction
  | cons a as ih =>
    obtain ⟨z,b⟩ := a
    have q := h (z,b) (by simp)
    have neg : b * p z < 0 := Int.mul_neg_of_pos_of_neg q.1 q.2
    rw [weighted]
    by_cases he : as = []
    · simp [he,weighted,neg]
    · have hh := ih he (fun t ht => h t (by simp [ht]))
      omega

def arithmetic (ts : List Term) : Bool :=
  !ts.isEmpty && ts.all (fun t => wellNamed t.1 && decide (0 < t.2)) &&
  (List.range 40).all (fun j => decide (0 ≤ column ts j))

def Interprets (u : Nat → Int) (v : Model) : Prop :=
  (∀ i, 0 ≤ u i) ∧ ∀ z, wellNamed z = true → ¬ v z → gap u z < 0

theorem arithmetic_valid {u : Nat → Int} {v : Model} (hv : Interprets u v)
    (ts : List Term) (ok : arithmetic ts = true) : Sat v (ts.map Prod.fst) := by
  unfold arithmetic at ok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have hn : ts ≠ [] := by
    intro he; subst ts; simp [List.isEmpty] at ok
  apply Classical.byContradiction
  intro no
  have hlt : weighted (gap u) ts < 0 := by
    apply negWeighted ts hn
    intro t ht
    obtain ⟨w,b⟩ := ok.1.2 t ht
    exact ⟨b, hv.2 _ w (fun h => no ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,h⟩)⟩
  unfold gap at hlt
  rw [distribute] at hlt
  exact (Int.not_le.mpr hlt) (nonnegDot _ ok.2 hv.1)

inductive Step where
  | given (clause : Clause)
  | dual (terms : List Term)
  | derived (clause : Clause) (hints : List Nat)

def conclusion : Step → Clause
  | .given c => c
  | .dual ts => ts.map Prod.fst
  | .derived c _ => c

def checkContext (v : Model) : Step → Prop
  | .given c => Sat v c
  | _ => True

def Good (v : Model) (db : Array Clause) : Prop :=
  ∀ (k : Nat) (h : k < db.size), Sat v db[k]

def earlier (db : Array Clause) (k : Nat) : Clause :=
  if h : k < db.size then db[k] else [1]

def stepOK (db : Array Clause) : Step → Bool
  | .given _ => true
  | .dual ts => arithmetic ts
  | .derived c ids => rup c (ids.map (earlier db))

def accepts : List Step → Array Clause → Bool
  | [], _ => false
  | s :: ss, db =>
    if stepOK db s then
      if (conclusion s).isEmpty then true
      else accepts ss (db.push (conclusion s))
    else false

theorem step_valid {u : Nat → Int} {v : Model} (hu : Interprets u v)
    (hv : Consistent v) (ht : v 1) {db : Array Clause} (hd : Good v db)
    (s : Step) (hm : checkContext v s) (ok : stepOK db s = true) :
    Sat v (conclusion s) := by
  cases s with
  | given c => exact hm
  | dual ts => exact arithmetic_valid hu ts ok
  | derived c ids =>
    apply rup_valid hv c (ids.map (earlier db)) _ ok
    intro d h
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
    unfold earlier
    split
    · exact hd _ _
    · exact ⟨1, by simp, ht⟩

theorem proof_sound {u : Nat → Int} {v : Model} (hu : Interprets u v)
    (hv : Consistent v) (ht : v 1) (ss : List Step)
    (hc : ∀ s, s ∈ ss → checkContext v s) (db : Array Clause)
    (hd : Good v db) (ok : accepts ss db = true) : False := by
  induction ss generalizing db with
  | nil => simp [accepts] at ok
  | cons s ss ih =>
    rw [accepts] at ok
    by_cases hs : stepOK db s = true
    · have h := step_valid hu hv ht hd s (hc s (by simp)) hs
      have hne : (conclusion s).isEmpty = false := by
        obtain ⟨w,hw,_⟩ := h
        cases e : conclusion s with
        | nil => simp [e] at hw
        | cons _ _ => rfl
      have hp : Good v (db.push (conclusion s)) := by
        intro k hlt
        rw [Array.get_push db (conclusion s) k hlt]
        split
        · exact hd _ _
        · exact h
      apply ih (fun t h => hc t (by simp [h])) _ hp
      simpa only [hs,hne,if_true,Bool.false_eq_true,if_false] using ok
    · simp [hs] at ok

theorem refutation {u : Nat → Int} {v : Model} (hu : Interprets u v)
    (hv : Consistent v) (ht : v 1) (ss : List Step)
    (hc : ∀ s, s ∈ ss → checkContext v s) (ok : accepts ss #[] = true) : False :=
  proof_sound hu hv ht ss hc #[] (by intro k h; simp at h; omega) ok

#print axioms refutation
end Ten
