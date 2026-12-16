/- Verified generation of the allocation clauses. The encodings here
   use four rows, ten-bit bundles and a fixed list of singleton masks.
   Soundness assumes the packed comparisons mean what they say on legal
   masks and different subsets in each row have different values. -/
import Kernel
open Ten
namespace Ten.Semantics

abbrev Allocation := Nat → Nat
abbrev Values := Nat → Nat → Int
abbrev Mask := Nat

def N := [0,1,2,3]
def goods := (List.range 10).map fun j => 2^j
def items (b : Mask) := goods.filter fun j => (b &&& j) != 0
def pop (b : Mask) : Nat := (items b).length
def ords : Array (Array Nat) := Id.run do
  let mut os := #[]
  for a in N do for b in N do for c in N do for d in N do
    if [a,b,c,d].eraseDups.length == 4 then os := os.push #[a,b,c,d]
  return os
def norm : Clause → Clause
  | [] => []
  | z :: c =>
    let rest := norm c
    if z = -1 ∨ z ∈ rest then rest else z :: rest

theorem memNorm {z : Int} {c : Clause} (h : z ∈ c) (ne : z ≠ -1) : z ∈ norm c := by
  induction c with
  | nil => contradiction
  | cons w ws ih =>
    rw [norm]
    simp only
    rcases List.mem_cons.mp h with eq | hm
    · subst w
      by_cases e : z ∈ norm ws <;> simp [ne,e]
    · have hr := ih hm
      split
      · exact hr
      · exact List.mem_cons.mpr (.inr hr)

theorem appMem {z : Int} {a b : Clause} : z ∈ (a ++ b) ↔ z ∈ a ∨ z ∈ b := by
  induction a with
  | nil => simp
  | cons w ws ih => simp [ih, or_assoc]

def spread (f : Nat → Clause) : List Nat → Clause
  | [] => []
  | i::is => f i ++ spread f is

theorem memSpread {z : Int} {f : Nat → Clause} {xs : List Nat} {i : Nat}
    (hi : i ∈ xs) (hz : z ∈ f i) : z ∈ spread f xs := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
    rw [spread]
    apply appMem.mpr
    rcases List.mem_cons.mp hi with eq | hm
    · rw [eq] at hz; exact .inl hz
    · exact .inr (ih hm)

theorem both {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  simpa only [Bool.and_eq_true] using h

theorem eitherB {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  simpa only [Bool.or_eq_true] using h

def cmp (i : Nat) (a b : Mask) : Int :=
  let u := a ^^^ (a &&& b)
  let v := b ^^^ (a &&& b)
  let sign : Int := if u > v then 1 else -1
  if u == v then -1
  else if u == 0 || v == 0 then sign
  else sign * Int.ofNat (((i+1)*1024 + max u v)*1024 + min u v)


def legal (x : Allocation) : Bool :=
  N.all fun i => x i < 1024 && N.all fun j => i == j || (x i &&& x j) == 0

def filled (y : Allocation) : Bool :=
  (N.foldl (fun seen i => seen ||| y i) 0) == 1023

def change (x y : Allocation) (i : Nat) : Bool := x i != y i

def EFX (u : Values) (y : Allocation) : Prop :=
  ∀ i, i ∈ N → ∀ j, j ∈ N → i ≠ j →
    ∀ g, g ∈ items (y j) → u i (y j - g) ≤ u i (y i)

def improves (u : Values) (x y : Allocation) (π : List Nat) : Prop :=
  ∃ i, (π.filter (change x y)).head? = some i ∧ u i (x i) < u i (y i)

def terminal (u : Values) (x : Allocation) (π : List Nat) : Prop :=
  ∀ y, legal y = true → EFX u y → filled y = false ∧ ¬ improves u x y π

def distinct (u : Values) : Prop :=
  ∀ i, i ∈ N → ∀ a b, a < 1024 → b < 1024 → a ≠ b → u i a ≠ u i b

def reflects (v : Model) (u : Values) : Prop :=
  ∀ i, i ∈ N → ∀ a b, a < 1024 → b < 1024 → (v (cmp i a b) ↔ u i b < u i a)

/-- If a negative guard fails, this is the actual priority order. -/
def priorities (v : Model) (π : List Nat) : Prop :=
  ∀ k : Nat, 2 ≤ k → k < 26 → ¬ v (-Int.ofNat k) → π = ords[k-2]!.toList

structure Bid where
  y : Allocation
  floorMask : Nat
  gate : Nat

def usable (x : Allocation) (b : Bid) : Bool :=
  legal b.y && N.all (fun i => !b.floorMask.testBit i || change x b.y i) &&
  (filled b.y || ((N.any (change x b.y)) && (b.gate == 0 || (2 ≤ b.gate && b.gate < 26))))

def floorAt (x : Allocation) (b : Bid) (i : Nat) :=
  if b.floorMask.testBit i then x i else b.y i

def efTests (l : Nat → Nat) (y : Allocation) (i : Nat) : Clause :=
  spread (fun j =>
    if i == j then [] else (items (y j)).map fun g => cmp i (y j - g) (l i)) N

def rowTests (x : Allocation) (b : Bid) (i : Nat) : Clause :=
  (if b.floorMask.testBit i then [cmp i (x i) (b.y i)] else []) ++
    efTests (floorAt x b) b.y i

def guards (x : Allocation) (b : Bid) : Clause :=
  if filled b.y then []
  else if b.gate == 0 then
    (N.filter (change x b.y)).map fun i => cmp i (x i) (b.y i)
  else
    (-Int.ofNat b.gate) ::
    (match (ords[b.gate-2]!.toList.filter (change x b.y)).head? with
     | none => []
     | some i => [cmp i (x i) (b.y i)])

def offered (x : Allocation) (b : Bid) : Clause :=
  norm (guards x b ++ spread (rowTests x b) N)

theorem bounded {x : Allocation} (hx : legal x = true) (i) (hi : i ∈ N) :
    x i < 1024 := by
  exact of_decide_eq_true (both (List.all_eq_true.mp hx i hi)).1

theorem false_raw {v : Model} (hv : Consistent v) (one : v 1) (c : Clause)
    (h : ¬ Sat v (norm c)) : FalseAt v c := by
  intro z hz ok
  have hne : z ≠ -1 := by
    rintro rfl
    exact hv 1 one ok
  exact h ⟨z, memNorm hz hne, ok⟩

theorem floor_sound {v : Model} {u : Values} {x : Allocation} {b : Bid}
    (hr : reflects v u) (hx : legal x = true) (hy : legal b.y = true)
    (i : Nat) (hi : i ∈ N) (hf : FalseAt v (rowTests x b i)) :
    u i (floorAt x b i) ≤ u i (b.y i) ∧ floorAt x b i < 1024 := by
  have bx := bounded hx i hi
  have byy := bounded hy i hi
  unfold floorAt
  split
  · rename_i he
    have hn := hf (cmp i (x i) (b.y i)) (by simp [rowTests,he])
    exact ⟨Int.not_lt.mp (fun h => hn ((hr i hi _ _ bx byy).mpr h)),bx⟩
  · exact ⟨Int.le_refl _,byy⟩

theorem efx_sound {v : Model} {u : Values} {x : Allocation} {b : Bid}
    (hr : reflects v u) (hx : legal x = true) (hy : legal b.y = true)
    (hf : FalseAt v (spread (rowTests x b) N)) :
    EFX u b.y := by
  intro i hi j hj hij g hg
  have f : FalseAt v (rowTests x b i) :=
    fun z hz => hf z (memSpread hi hz)
  obtain ⟨hle,hb⟩ := floor_sound hr hx hy i hi f
  have hz : cmp i (b.y j - g) (floorAt x b i) ∈ efTests (floorAt x b) b.y i := by
    unfold efTests
    apply memSpread hj
    simp only [hij,beq_iff_eq,if_false]
    exact List.mem_map.mpr ⟨g,hg,rfl⟩
  have hneg := f _ (appMem.mpr (.inr hz))
  have hlt : b.y j - g < 1024 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (bounded hy j hj)
  exact Int.le_trans (Int.not_lt.mp (fun hit => hneg ((hr i hi _ _ hlt hb).mpr hit))) hle


theorem priority_sound {v : Model} {u : Values} {x : Allocation} {π : List Nat} {b : Bid}
    (hr : reflects v u) (hg : distinct u) (hx : legal x = true) (hy : legal b.y = true)
    (perm : ∀ i, i ∈ π ↔ i ∈ N) (hp : priorities v π)
    (hc : N.any (change x b.y) = true)
    (hk : b.gate == 0 || (2 ≤ b.gate && b.gate < 26))
    (partialY : filled b.y = false)
    (h : FalseAt v (guards x b)) : improves u x b.y π := by
  simp only [List.any_eq_true] at hc
  obtain ⟨a,ha,hc'⟩ := hc
  have hma : a ∈ π.filter (change x b.y) :=
    List.mem_filter.mpr ⟨(perm a).mpr ha,hc'⟩
  cases hd : π.filter (change x b.y) with
  | nil => simp [hd] at hma
  | cons i xs =>
    have hm : i ∈ π.filter (change x b.y) := by simp [hd]
    obtain ⟨hi,hci⟩ := List.mem_filter.mp hm
    have hn := (perm i).mp hi
    have he : x i ≠ b.y i := by simpa [change] using hci
    have hnot : ¬ v (cmp i (x i) (b.y i)) := by
      apply h
      unfold guards
      rw [partialY]
      simp only [Bool.false_eq_true,if_false]
      split
      · exact List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨hn,hci⟩,rfl⟩
      · rename_i hgate
        have hg0 : ¬ (b.gate == 0) = true := hgate
        have hs := both ((eitherB hk).resolve_left hg0)
        have hpri := hp b.gate (of_decide_eq_true hs.1) (of_decide_eq_true hs.2)
          (h _ (by simp [guards,partialY,hg0]))
        rw [← hpri,hd]
        simp
    have bx := bounded hx i hn
    have byy := bounded hy i hn
    have hu : u i (x i) ≤ u i (b.y i) :=
      Int.not_lt.mp (fun hit => hnot ((hr i hn _ _ bx byy).mpr hit))
    exact ⟨i,by simp [hd],by have t := hg i hn _ _ bx byy he; omega⟩

theorem offered_sound {v : Model} {u : Values} {x : Allocation} {π : List Nat}
    (hv : Consistent v) (ht : v 1) (hr : reflects v u) (hg : distinct u)
    (hx : legal x = true) (perm : ∀ i, i ∈ π ↔ i ∈ N) (hp : priorities v π)
    (maximum : terminal u x π) (b : Bid) (ok : usable x b = true) :
    Sat v (offered x b) := by
  apply Classical.byContradiction
  intro h
  have hf := false_raw hv ht _ h
  have hf' : FalseAt v (spread (rowTests x b) N) :=
    fun z hz => hf z (appMem.mpr (.inr hz))
  have hf'' : FalseAt v (guards x b) :=
    fun z hz => hf z (appMem.mpr (.inl hz))
  unfold usable at ok
  have hy := (both (both ok).1).1
  have hefx := efx_sound hr hx hy hf'
  obtain ⟨partialY,noBetter⟩ := maximum b.y hy hefx
  have gain := (both ok).2
  rw [partialY] at gain
  simp only [Bool.false_or] at gain
  have hh := both gain
  exact noBetter (priority_sound hr hg hx hy perm hp hh.1 hh.2 partialY hf'')

#print axioms offered_sound
end Ten.Semantics
