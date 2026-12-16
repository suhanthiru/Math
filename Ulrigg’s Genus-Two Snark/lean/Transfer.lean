import Palette

/- A kernel-checkable certificate of an implication between two coloring
   problems. A mask denotes the XOR of colors of named old edges. The
   certificate maps each new edge to a known nonzero mask and gives linear
   combinations of old vertex equations for the new vertex equations. -/
namespace Snark.Transfer
open Color

abbrev K := BitVec 2
def hue : Color → K
  | red => 1
  | green => 2
  | blue => 3

def name (x : K) : Color := if x == 1 then red else if x == 2 then green else blue

theorem distinct : ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^^^ (y ^^^ z) = 0 →
    name x ≠ name y ∧ name y ≠ name z ∧ name x ≠ name z := by decide +kernel

theorem triple {a b d : Color} (u : a ≠ b) (v : b ≠ d) (w : a ≠ d) :
    hue a ^^^ (hue b ^^^ hue d) = 0 := by
  cases a <;> cases b <;> cases d <;> first | contradiction | decide

def expand (f : Nat → K) : Nat → Nat → K
  | 0, _ => 0
  | n+1, x => expand f n x ^^^ (if x.testBit n then f n else 0)

theorem mixed : ∀ a b c d : K, (a ^^^ b) ^^^ (c ^^^ d) =
    (a ^^^ c) ^^^ (b ^^^ d) := by decide +kernel

theorem expand_xor (f : Nat → K) (x y n : Nat) :
    expand f n (x ^^^ y) = expand f n x ^^^ expand f n y := by
  induction n with
  | zero => simp [expand]
  | succ k ih =>
    simp only [expand,Nat.testBit_xor,ih]
    rw [mixed (expand f k x) _ (expand f k y)]
    cases x.testBit k <;> cases y.testBit k <;> simp

theorem expand_bit (f : Nat → K) (j n : Nat) :
    expand f n (bit j) = if j < n then f j else 0 := by
  induction n with
  | zero => simp [expand]
  | succ k ih =>
    rw [expand,ih]
    have b : (bit j).testBit k = decide (j=k) := by
      simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow]
    rw [b]
    by_cases p : j = k
    · subst j
      simp
    · have t : (j < k+1) = (j < k) := propext (by omega)
      simp [t,p]

structure Linear (F : Nat → K) : Prop where
  zero : F 0 = 0
  add : ∀ x y, F (x ^^^ y) = F x ^^^ F y

theorem linear (f : Nat → K) (n : Nat) : Linear (expand f n) := by
  constructor
  · induction n with
    | zero => rfl
    | succ k ih => simp [expand,ih]
  · intro x y
    exact expand_xor f x y n

def slot (r : Rotation) (e : Edge) : Nat := 3*e.1 + (row r e.1).idxOf e.2
def unSlot (r : Rotation) (i : Nat) : Edge :=
  (i/3, (row r (i/3))[i%3]?.getD 0)

def safe (r : Rotation) (e : Edge) :=
  decide (slot r e < 3*r.length ∧ unSlot r (slot r e) = e)

def unit (r : Rotation) (e : Edge) := bit (slot r e)
def total (g : Edge → Nat) (es : List Edge) : Nat :=
  es.foldr (fun e n => g e ^^^ n) 0

def reliable (r : Rotation) := (incident r).all (fun es => es.all (safe r))
def zeroRows (r : Rotation) := (incident r).map (total (unit r))
def liveEdges (r : Rotation) := (incident r).flatMap (fun es => es.map (unit r))

structure Facts (F : Nat → K) (Z N : List Nat) : Prop where
  eq : ∀ z ∈ Z, F z = 0
  ne : ∀ n ∈ N, F n ≠ 0

theorem Facts.withEq {F Z N m} (p : Facts F Z N) (h : F m = 0) :
    Facts F (m::Z) N := by
  refine ⟨?_,p.ne⟩
  intro x hx
  rcases List.mem_cons.mp hx with e|e
  · exact e.symm ▸ h
  · exact p.eq x e

theorem Facts.withNe {F Z N m} (p : Facts F Z N) (h : F m ≠ 0) :
    Facts F Z (m::N) := by
  refine ⟨p.eq,?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with e|e
  · exact e.symm ▸ h
  · exact p.ne x e

def lift (r : Rotation) (c : Coloring) :=
  expand (fun i => hue (c (unSlot r i))) (3*r.length)

theorem unit_lift {r : Rotation} {e : Edge} (c : Coloring) (h : safe r e = true) :
    lift r c (unit r e) = hue (c e) := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  unfold lift unit
  rw [expand_bit,if_pos a,b]

theorem sum_lift {r : Rotation} {c : Coloring} {es : List Edge}
    (h : proper c es) (hs : es.all (safe r) = true) :
    lift r c (total (unit r) es) = 0 := by
  obtain ⟨a,b,d,e,x,y,z⟩ := h
  match es with
  | [i,j,k] =>
    simp only [List.all_cons,Bool.and_eq_true_iff] at hs
    have add := (linear (fun i => hue (c (unSlot r i))) (3*r.length)).add
    change ∀ a b, lift r c (a ^^^ b) = lift r c a ^^^ lift r c b at add
    simp only [total,List.foldr_cons,List.foldr_nil,Nat.xor_zero]
    rw [add,add,unit_lift c hs.1,unit_lift c hs.2.1,unit_lift c hs.2.2.1]
    simp at e
    rw [e.1,e.2.1,e.2.2]
    exact triple x y z
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at e

theorem obtain_facts {r : Rotation} (ht : Tait r) (ok : reliable r = true) :
    ∃ F, Linear F ∧ Facts F (zeroRows r) (liveEdges r) := by
  obtain ⟨c,h⟩ := ht
  refine ⟨lift r c, linear _ _, ?_, ?_⟩
  · intro x hx
    obtain ⟨es,he,rfl⟩ := List.mem_map.mp hx
    exact sum_lift (h es he) (List.all_eq_true.mp ok es he)
  · intro x hx
    obtain ⟨es,he,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨e,hi,rfl⟩ := List.mem_map.mp hx
    rw [unit_lift c (List.all_eq_true.mp (List.all_eq_true.mp ok es he) e hi)]
    cases c e <;> decide

def combination (Z : List Nat) (indices : Row) : Nat :=
  indices.foldr (fun i x => Z[i]?.getD 0 ^^^ x) 0

theorem combine_eq {F Z N} (l : Linear F) (p : Facts F Z N) (a : Row) :
    F (combination Z a) = 0 := by
  induction a with
  | nil => exact l.zero
  | cons i is ih =>
    change F (Z[i]?.getD 0 ^^^ combination Z is) = 0
    rw [l.add,ih]
    cases h : Z[i]? with
    | none => simp [l.zero]
    | some x =>
      obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp h
      simp [p.eq _ (List.getElem_mem _)]

def image (s : Rotation) (key : Row) (e : Edge) : Nat :=
  key[slot s e]?.getD 0

def proves (s : Rotation) (Z N key : Row) (proofs : List Row) : Bool :=
  let extra := proofs.map (combination Z)
  let g := image s key
  (incident s).all fun es =>
    (es.length == 3) && es.all (fun e => N.contains (g e)) && extra.contains (total g es)

theorem transfer {F Z N s key proofs} (l : Linear F) (p : Facts F Z N)
    (ok : proves s Z N key proofs = true) : Tait s := by
  let g := image s key
  refine ⟨fun e => name (F (g e)), ?_⟩
  intro es he
  obtain ⟨hj,hz⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok es he)
  obtain ⟨hn,hb⟩ := Bool.and_eq_true_iff.mp hj
  have length : es.length = 3 := eq_of_beq hn
  have eq : F (total g es) = 0 := by
    obtain ⟨a,_,e⟩ := List.mem_map.mp (List.contains_iff_mem.mp hz)
    exact e ▸ combine_eq l p a
  have ne : ∀ e ∈ es, F (g e) ≠ 0 := fun e h =>
    p.ne _ (List.contains_iff_mem.mp (List.all_eq_true.mp hb e h))
  match es with
  | [i,j,k] =>
    simp only [total,List.foldr_cons,List.foldr_nil,Nat.xor_zero] at eq
    rw [l.add,l.add] at eq
    exact ⟨_,_,_, rfl, distinct _ _ _ (ne i (by simp)) (ne j (by simp)) (ne k (by simp)) eq⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at length

#print axioms transfer
end Snark.Transfer
