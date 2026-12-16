import Init

/-!
Combinatorial model of the defect cycles. A position x also indexes the
forward cycle edge {x, next x}. Types are X = 2, Y = 1 and Z = 0. A link
is a direct spoke to another cycle. Meet relates two positions at the
same shared center. A triple center gives all three pairs.
-/
namespace Selection

def walk {V : Type} (f : V → V) : Nat → V → V
  | 0, v => v
  | i+1, v => f (walk f i v)

theorem walk_succ {V : Type} (f : V → V) (k : Nat) (x : V) :
    walk f (k+1) x = walk f k (f x) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

theorem walk_add {V : Type} (f : V → V) (k j : Nat) (x : V) :
    walk f (k+j) x = walk f j (walk f k x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

/-- Disjoint nonempty cyclic orders, with odd periods and no period below five. -/
structure Board (V C : Type) where
  own : V → C
  rank : C → Nat
  bound : ∀ c, rank c ≤ 2
  point : ∀ c, ∃ x, own x = c
  next : V → V
  prev : V → V
  pn : ∀ x, prev (next x) = x
  np : ∀ x, next (prev x) = x
  onext : ∀ x, own (next x) = own x
  orbit : ∀ {x y}, own x = own y → ∃ i, walk next i x = y
  odd : ∀ x, ∃ k, walk next (2*k+1) x = x
  len1 : ∀ x, next x ≠ x
  len2 : ∀ x, next (next x) ≠ x
  link : V → V → Prop
  meet : V → V → Prop
  mark : V → Prop

namespace Board
variable {V C : Type} (b : Board V C)

def rk (x : V) := b.rank (b.own x)
def Adj (x y : V) := b.next x = y ∨ b.next y = x
def Two (x y : V) := b.next (b.next x) = y ∨ b.next (b.next y) = x
def Hit (e x : V) := x = e ∨ x = b.next e
def Near (e x : V) := b.Hit e x ∨ x = b.prev e ∨ x = b.next (b.next e)
def Linked (p : V) := ∃ q, b.link p q
def Shared (p : V) := ∃ q, b.meet p q
def Clean (p : V) := ¬b.Linked p ∧ ¬b.mark p ∧ ¬b.Shared p
def Down (p : V) := ∃ q, b.meet p q ∧ b.rk q < b.rk p
def Dense (c : C) := ∀ x, b.own x = c → b.Linked x ∨ b.Linked (b.next x)
def Partner (c d : C) := ∃ p q, b.own p = c ∧ b.own q = d ∧ b.link p q
def SetAside (c : C) := b.Dense c ∧ ∃ d, b.Partner c d ∧ b.Dense d
def Plain (e : V) := ∀ x, b.Hit e x → ¬b.Linked x ∧ ¬b.mark x
def Silent (e : V) := ∀ x, b.Hit e x → ¬b.Shared x
def Conflict (e f : V) :=
  (∃ p q, b.Hit e p ∧ b.link p q ∧ b.Near f q) ∨
  (∃ p q, b.Hit f p ∧ b.link p q ∧ b.Near e q) ∨
  (∃ p q, b.Hit e p ∧ b.meet p q ∧ b.Hit f q)

/-- Precisely the local information used in the selection proof. -/
structure Rules : Prop where
  link_sym : ∀ {x y}, b.link x y → b.link y x
  link_fun : ∀ {x y z}, b.link x y → b.link x z → y = z
  link_diff : ∀ {x y}, b.link x y → b.own x ≠ b.own y
  link_top : ∀ {x y}, b.link x y → b.rk x = 2
  len3 : ∀ {x}, b.Linked x ∨ b.Shared x → b.next (b.next (b.next x)) ≠ x
  meet_sym : ∀ {x y}, b.meet x y → b.meet y x
  meet_diff : ∀ {x y}, b.meet x y → b.rk x ≠ b.rk y
  meet_clique : ∀ {x y z}, b.meet x y → b.meet y z → x ≠ z → b.meet x z
  shared_free : ∀ {x}, b.Shared x → ¬ b.Linked x ∧ ¬ b.mark x
  mark_free : ∀ {x}, b.mark x → ¬ b.Linked x
  mark_adj : ∀ {x y}, b.Adj x y → b.mark x → b.Clean y
  mark_two : ∀ {x y}, b.Two x y → b.mark x → ¬ b.Linked y ∧ ¬ b.mark y
  link_adj : ∀ {x y}, b.Adj x y → b.Linked x → ¬ b.Shared y
  target : ∀ {x y u v}, b.Adj x y ∨ b.Two x y →
    b.link x u → b.link y v → b.own u = b.own v
  adj_types : ∀ {x y u v}, b.Adj x y → b.meet x u → b.meet y v → b.rk u = b.rk v
  adj_down : ∀ {x y u v}, b.Adj x y → b.meet x u → b.meet y v →
    b.rk u < b.rk x → b.own u = b.own v
  transfer : ∀ {x y u v p}, b.Adj x y → b.meet x u → b.meet y v →
    b.rk u = 2 → b.rk v = 2 → b.own u ≠ b.own v → b.Two u p →
    ¬ b.mark p ∧ ∀ q, b.link p q → b.own q = b.own v

attribute [simp] pn np onext

@[simp] theorem oprev (x : V) : b.own (b.prev x) = b.own x := by
  have h := b.onext (b.prev x)
  rw [b.np] at h
  exact h.symm

@[simp] theorem rn (x : V) : b.rk (b.next x) = b.rk x := by simp [rk]
@[simp] theorem rp (x : V) : b.rk (b.prev x) = b.rk x := by simp [rk]

theorem next_inj {x y : V} (h : b.next x = b.next y) : x = y := by
  simpa using congrArg b.prev h

theorem gap {x : V} : b.prev x ≠ b.next x := by
  intro h
  exact b.len2 x (h ▸ b.np x : b.next (b.next x) = x)

theorem adj_sym {x y : V} (h : b.Adj x y) : b.Adj y x := Or.symm h
theorem two_sym {x y : V} (h : b.Two x y) : b.Two y x := Or.symm h
theorem adj_next (x : V) : b.Adj x (b.next x) := .inl rfl
theorem adj_prev (x : V) : b.Adj (b.prev x) x := .inl (b.np x)
theorem two_next (x : V) : b.Two x (b.next (b.next x)) := .inl rfl
theorem left (x : V) : b.Hit x x := .inl rfl
theorem right (x : V) : b.Hit x (b.next x) := .inr rfl

theorem adj_diff {x y : V} (h : b.Adj x y) : x ≠ y := by
  rintro rfl
  exact b.len1 x (h.elim id id)

theorem adj_own {x y : V} (h : b.Adj x y) : b.own x = b.own y := by
  rcases h with rfl | rfl <;> simp

theorem hit_own {e x : V} (h : b.Hit e x) : b.own x = b.own e := by
  rcases h with rfl | rfl <;> simp

theorem near_own {e x : V} (h : b.Near e x) : b.own x = b.own e := by
  rcases h with h | rfl | rfl
  · exact b.hit_own h
  all_goals simp

theorem two_hit {e x y : V} (hx : b.Hit e x) (hy : b.Hit e y) (ne : x ≠ y) :
    b.Adj x y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact False.elim (ne rfl)
  · exact b.adj_next _
  · exact b.adj_sym (b.adj_next _)
  · exact False.elim (ne rfl)

theorem adj_hits {x y : V} (h : b.Adj x y) :
    ∃ e, b.Hit e x ∧ b.Hit e y ∧ ∀ z, b.Hit e z → z = x ∨ z = y := by
  rcases h with rfl | rfl
  · exact ⟨_, b.left _, b.right _, fun _ h => h⟩
  · exact ⟨_, b.right _, b.left _, fun _ h => Or.symm h⟩

theorem forward (P : V → Prop) {x y : V} (ho : b.own x = b.own y)
    (hx : P x) (step : ∀ z, b.own z = b.own x → P z → P (b.next z)) : P y := by
  obtain ⟨k,rfl⟩ := b.orbit ho
  suffices ∀ n, b.own (walk b.next n x) = b.own x ∧ P (walk b.next n x) from
    (this k).2
  intro n
  induction n with
  | zero => exact ⟨rfl,hx⟩
  | succ n ih => exact ⟨(b.onext _).trans ih.1, step _ ih.1 ih.2⟩

theorem same_shade (c : C) (P : V → Prop) :
    ∃ x, b.own x = c ∧ (P x ↔ P (b.next x)) := by
  obtain ⟨p,hp⟩ := b.point c
  apply Classical.byContradiction
  intro h
  have flip : ∀ x, b.own x = c → (P (b.next x) ↔ ¬ P x) := by
    intro x hx
    have hn : ¬(P x ↔ P (b.next x)) := fun ht => h ⟨x,hx,ht⟩
    grind
  have even : ∀ k, b.own (walk b.next (2*k) p) = c ∧
      (P (walk b.next (2*k) p) ↔ P p) := by
    intro k
    induction k with
    | zero => exact ⟨hp, .rfl⟩
    | succ k ih =>
      rw [Nat.mul_succ, walk, walk, b.onext, b.onext, flip _ ((b.onext _).trans ih.1),
          flip _ ih.1]
      exact ⟨ih.1, by rw [Classical.not_not, ih.2]⟩
  obtain ⟨k,hk⟩ := b.odd p
  have bad := flip _ (even k).1
  rw [show b.next (walk b.next (2*k) p) = p from hk, (even k).2] at bad
  exact iff_not_self bad

end Board
end Selection
