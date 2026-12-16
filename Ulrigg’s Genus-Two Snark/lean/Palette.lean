import MapCheck

/- Verified elimination of partial colorings by joining clusters of rows.
   Each edge is represented by three bit positions. All three positions
   must decode correctly before a row can participate in the proof. -/
namespace Snark.Palette
open Color

def col (d : Color) : Nat :=
  match d with | red => 0 | green => 1 | blue => 2

def pos (r : Rotation) (e : Edge) (d : Color) : Nat :=
  9*e.1 + 3*(row r e.1).idxOf e.2 + col d

def inv (r : Rotation) (i : Nat) : Edge × Color :=
  let a := i/9
  ((a, (row r a)[i/3%3]?.getD 0),
   if i%3 == 0 then red else if i%3 == 1 then green else blue)

def checked (r : Rotation) (e : Edge) : Bool :=
  decide (inv r (pos r e red) = (e,red) ∧
          inv r (pos r e green) = (e,green) ∧
          inv r (pos r e blue) = (e,blue))

def induced (r : Rotation) (c : Coloring) (i : Nat) :=
  decide (c (inv r i).1 = (inv r i).2)

theorem recovered {r : Rotation} {e : Edge} (h : checked r e = true)
    (c : Coloring) (d : Color) :
    induced r c (pos r e d) = decide (c e = d) := by
  have z := of_decide_eq_true h
  have eh : inv r (pos r e d) = (e,d) := by
    cases d
    · exact z.1
    · exact z.2.1
    · exact z.2.2
  simp [induced,eh]

def agrees (f : Nat → Bool) (dom value : Nat) : Prop :=
  ∀ i, value.testBit i = (f i && dom.testBit i)

theorem single (f : Nat → Bool) (a : Nat) :
    agrees f (bit a) (if f a then bit a else 0) := by
  intro i
  by_cases h : a = i
  · subst i
    cases f a <;> simp [bit,Nat.shiftLeft_eq]
  · split <;> simp [bit,Nat.shiftLeft_eq,h]

theorem union {f : Nat → Bool} {m n a b : Nat} (x : agrees f m a) (y : agrees f n b) :
    agrees f (m ||| n) (a ||| b) := by
  intro i
  rw [Nat.testBit_or,Nat.testBit_or,x,y]
  cases f i <;> simp

theorem merge {f : Nat → Bool} {m n a b : Nat} (x : agrees f m a) (y : agrees f n b) :
    a &&& n = b &&& m ∧ agrees f (m ^^^ n) (a ^^^ b) := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_and,x,y]
    simp [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  · intro i
    rw [Nat.testBit_xor,Nat.testBit_xor,x,y,Bool.and_xor_distrib_left]

def mask (r : Rotation) (e : Edge) :=
  bit (pos r e red) ||| bit (pos r e green) ||| bit (pos r e blue)

theorem encoded {r : Rotation} {e : Edge} (h : checked r e = true) (c : Coloring) :
    agrees (induced r c) (mask r e) (bit (pos r e (c e))) := by
  have a := single (induced r c) (pos r e red)
  have b := single (induced r c) (pos r e green)
  have d := single (induced r c) (pos r e blue)
  rw [recovered h] at a b d
  have g := union (union a b) d
  unfold mask
  cases he : c e <;> simp [he] at g ⊢ <;> exact g

def domain (r : Rotation) : List Edge → Nat
  | [] => 0
  | e::es => mask r e ||| domain r es

def value (r : Rotation) : List Edge → List Color → Nat
  | e::es, d::ds => bit (pos r e d) ||| value r es ds
  | _,_ => 0

theorem full {r : Rotation} {es : List Edge} (h : es.all (checked r) = true) (c : Coloring) :
    agrees (induced r c) (domain r es) (value r es (es.map c)) := by
  induction es with
  | nil => simp [agrees,domain,value]
  | cons e es ih =>
    obtain ⟨he,hr⟩ := Bool.and_eq_true_iff.mp h
    exact union (encoded he c) (ih hr)

structure Table where
  dom : Nat
  vals : List Nat

def live (f : Nat → Bool) (t : Table) :=
  ∃ x ∈ t.vals, agrees f t.dom x

def start (r : Rotation) (es : List Edge) : Table :=
  ⟨domain r es, palette.map (value r es)⟩

def uniqueNat (a : List Nat) : List Nat :=
  a.foldr (fun x xs => if xs.contains x then xs else x::xs) []

theorem keep {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ∈ uniqueNat xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    change x ∈ (if (uniqueNat ys).contains y then uniqueNat ys else y :: uniqueNat ys)
    rcases List.mem_cons.mp h with e|h
    · subst y
      split
      · exact List.contains_iff_mem.mp (by assumption)
      · exact List.mem_cons_self ..
    · split
      · exact ih h
      · exact List.mem_cons_of_mem _ (ih h)

def join (s t : Table) : Table :=
  ⟨s.dom ^^^ t.dom,
   uniqueNat (s.vals.flatMap fun x =>
      t.vals.filterMap fun y =>
        if x &&& t.dom == y &&& s.dom then some (x ^^^ y) else none)⟩

theorem preserves {s t : Table} {f : Nat → Bool} (a : live f s) (b : live f t) :
    live f (join s t) := by
  obtain ⟨x,hx,cx⟩ := a
  obtain ⟨y,hy,cy⟩ := b
  obtain ⟨eq,h⟩ := merge cx cy
  refine ⟨x ^^^ y, keep (List.mem_flatMap.mpr ⟨x,hx,
    List.mem_filterMap.mpr ⟨y,hy,?_⟩⟩),h⟩
  simp only [eq,beq_self_eq_true,↓reduceIte]

inductive Plan where
  | leaf (i : Nat)
  | node (s t : Plan)

def get (r : Rotation) (i : Nat) := (incident r)[i]?.getD []

def valid (r : Rotation) : Plan → Bool
  | .leaf i => decide (i < (incident r).length) && (get r i).all (checked r)
  | .node s t => valid r s && valid r t

def evaluate (r : Rotation) : Plan → Table
  | .leaf i => start r (get r i)
  | .node s t => join (evaluate r s) (evaluate r t)

theorem live_of_proper {r : Rotation} {c : Coloring} (p : Plan)
    (h : ∀ es ∈ incident r, proper c es) (ok : valid r p = true) :
    live (induced r c) (evaluate r p) := by
  induction p with
  | leaf i =>
    obtain ⟨hi,hc⟩ := Bool.and_eq_true_iff.mp ok
    have belongs : get r i ∈ incident r := by
      unfold get
      rw [List.getElem?_eq_getElem (of_decide_eq_true hi)]
      exact List.getElem_mem _
    have he := colors_at_vertex (h (get r i) belongs)
    exact ⟨_,List.mem_map.mpr ⟨_,he,rfl⟩,full hc c⟩
  | node s t ih ig =>
    obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp ok
    exact preserves (ih hs) (ig ht)

def rejects (r : Rotation) (p : Plan) : Bool :=
  valid r p && (evaluate r p).vals.isEmpty

theorem sound {r : Rotation} {p : Plan} (h : rejects r p = true) : ¬ Tait r := by
  obtain ⟨hp,empty⟩ := Bool.and_eq_true_iff.mp h
  rintro ⟨c,hc⟩
  obtain ⟨x,hx,_⟩ := live_of_proper p hc hp
  rw [List.isEmpty_iff.mp empty] at hx
  exact List.not_mem_nil hx

#print axioms sound
end Snark.Palette
