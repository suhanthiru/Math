import Network

/-! Sum conservation on an arbitrary vertex shore by counting each
incidence in both orders. All edges retain their own names. -/
namespace Removable.Cubic
noncomputable section
open Classical

variable {E V X Y : Type}

structure Enumeration (X : Type) where
  items : List X
  once : items.Nodup
  all : ∀ x, x ∈ items

def bitSum : List X → (X → Bool) → Bool
  | [], _ => false
  | a :: t, f => f a ^^ bitSum t f

@[simp] theorem bitSum_false (l : List X) :
    bitSum l (fun _ => false) = false := by
  induction l <;> simp_all [bitSum]

theorem bitSum_add (l : List X) (f g : X → Bool) :
    bitSum l (fun i => f i ^^ g i) = (bitSum l f ^^ bitSum l g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [bitSum,ih]
    exact (by decide : ∀ a b c d : Bool,
      (a ^^ b ^^ (c ^^ d)) = (a ^^ c ^^ (b ^^ d))) _ _ _ _

theorem bitSum_sym (l : List X) (m : List Y) (f : X → Y → Bool) :
    bitSum l (fun x => bitSum m (f x)) =
    bitSum m (fun y => bitSum l (fun x => f x y)) := by
  induction l with
  | nil => simp [bitSum]
  | cons a l ih =>
    simp only [bitSum,ih]
    exact (bitSum_add m (f a) _).symm

theorem bitSum_pick (l : List X) (h : l.Nodup) (j : X) (f : X → Bool) :
    bitSum l (fun i => mark i j && f i) = if j ∈ l then f j else false := by
  induction l with
  | nil => simp [bitSum]
  | cons i l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    rw [bitSum,ih nd]
    by_cases p : i = j
    · subst i; simp [ne]
    · simp [mark_off p,Ne.symm p]

theorem Enumeration.pick (t : Enumeration X) (j : X) (f : X → Bool) :
    bitSum t.items (fun i => mark i j && f i) = f j := by
  rw [bitSum_pick _ t.once,if_pos (t.all j)]

theorem bitSum_gate (l : List X) (f : X → Bool) (a : Bool) :
    bitSum l (fun x => a && f x) = (a && bitSum l f) := by
  cases a <;> simp

theorem and_xor (x y z : Bool) :
    ((x ^^ y) && z) = ((x && z) ^^ (y && z)) := by
  cases x <;> cases y <;> cases z <;> decide

variable (G : Cubic V E)

def crossing (s : V → Bool) (e : E) := s (G.l e) ^^ s (G.r e)
def touched (s : V → Bool) (e : E) : Prop :=
  s (G.l e) = true ∨ s (G.r e) = true

theorem incidence_distinct (v : V) (e : E) :
    (mark e (G.a v) ^^ mark e (G.b v) ^^ mark e (G.c v)) =
    (mark v (G.l e) ^^ mark v (G.r e)) := G.bd_single e v

theorem cut_identity (vs : Enumeration V) (es : Enumeration E)
    (s : V → Bool) (f : E → Bool) :
    bitSum es.items (fun e => G.crossing s e && f e) =
    bitSum vs.items (fun v => s v && G.bd f v) := by
  let F := fun (v : V) (e : E) =>
    s v && ((mark v (G.l e) ^^ mark v (G.r e)) && f e)
  have he (e : E) : bitSum vs.items (fun v => F v e) =
      (G.crossing s e && f e) := by
    have aux (v : V) : F v e =
        ((mark v (G.l e) && (s v && f e)) ^^
         (mark v (G.r e) && (s v && f e))) := by
      dsimp [F]
      exact (by decide : ∀ a b c d : Bool,
        (a && ((b ^^ c) && d)) = ((b && (a && d)) ^^ (c && (a && d)))) _ _ _ _
    simp only [aux]
    rw [bitSum_add, vs.pick _ (fun v => s v && f e),
      vs.pick _ (fun v => s v && f e), crossing, and_xor]
  have hv (v : V) : bitSum es.items (F v) = (s v && G.bd f v) := by
    dsimp [F]
    rw [bitSum_gate]
    simp only [← G.incidence_distinct v, and_xor]
    rw [bitSum_add, bitSum_add, es.pick, es.pick, es.pick]
    rfl
  have q := bitSum_sym vs.items es.items F
  simp only [hv,he] at q
  exact q.symm

abbrev Label := Bool × Bool

def onSide (s : V → Bool) (x : E → Label) : Prop :=
  ∀ v, s v = true → zeroAt (x (G.a v)) (x (G.b v)) (x (G.c v))

def accepts (s : V → Bool) (D : E → Prop) : Prop :=
  ∃ x, G.onSide s x ∧ ∀ e, G.touched s e → (x e = kz ↔ D e)

theorem shore_bits (vs : Enumeration V) (es : Enumeration E)
    (s : V → Bool) (x : E → Label) (h : G.onSide s x)
    (b : Label → Bool) (sel : b = Prod.fst ∨ b = Prod.snd) :
    bitSum es.items (fun e => G.crossing s e && b (x e)) = false := by
  rw [G.cut_identity vs es s (fun e => b (x e))]
  have z (v : V) : (s v && G.bd (fun e => b (x e)) v) = false := by
    cases c : s v with
    | false => rfl
    | true =>
      rcases sel with rfl | rfl
      · exact congrArg Prod.fst (h v c)
      · exact congrArg Prod.snd (h v c)
  simp only [z,bitSum_false]

structure CutTwo (s : V → Bool) (p q : E) : Prop where
  ne : p ≠ q
  ports : ∀ e, G.crossing s e = (mark e p ^^ mark e q)

structure CutThree (s : V → Bool) (p q r : E) : Prop where
  ne : allDiff p q r
  ports : ∀ e, G.crossing s e = (mark e p ^^ mark e q ^^ mark e r)

theorem sum_two (vs : Enumeration V) (es : Enumeration E)
    {s : V → Bool} {p q : E} (c : G.CutTwo s p q)
    {x : E → Label} (h : G.onSide s x) : x p = x q := by
  have z (b : Label → Bool) (hb : b = Prod.fst ∨ b = Prod.snd) :
      b (x p) = b (x q) := by
    have Q := G.shore_bits vs es s x h b hb
    simp only [c.ports, and_xor] at Q
    rw [bitSum_add,es.pick _ (fun e => b (x e)),es.pick _ (fun e => b (x e))] at Q
    exact (by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ Q
  exact Prod.ext (z _ (Or.inl rfl)) (z _ (Or.inr rfl))

theorem sum_three (vs : Enumeration V) (es : Enumeration E)
    {s : V → Bool} {p q r : E} (c : G.CutThree s p q r)
    {x : E → Label} (h : G.onSide s x) : zeroAt (x p) (x q) (x r) := by
  have z (b : Label → Bool) (hb : b = Prod.fst ∨ b = Prod.snd) :
      (b (x p) ^^ b (x q) ^^ b (x r)) = false := by
    have Q := G.shore_bits vs es s x h b hb
    simp only [c.ports, and_xor] at Q
    rw [bitSum_add,bitSum_add,es.pick _ (fun e => b (x e)),
        es.pick _ (fun e => b (x e)),es.pick _ (fun e => b (x e))] at Q
    exact Q
  exact Prod.ext (z _ (Or.inl rfl)) (z _ (Or.inr rfl))

#print axioms sum_two
#print axioms sum_three

end
end Removable.Cubic
