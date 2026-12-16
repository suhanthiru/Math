import Network.Duo

/-! Index a cycle starting from any specified link. -/
namespace Network
open Selection

theorem Wheel.shift (w : Wheel) (i : w.Pos) (k : Nat) (hk : k < w.n) :
    (walk w.next k i).val =
      if i.val+k < w.n then i.val+k else i.val+k-w.n := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk,w.next_val,ih (by omega)]
    split <;> split <;> split <;> omega

theorem Wheel.shifts_inj (w : Wheel) (i : w.Pos) {k j : Nat} (hk : k < w.n) (hj : j < w.n)
    (eq : walk w.next k i = walk w.next j i) : k = j := by
  have e := congrArg Fin.val eq
  rw [w.shift i k hk,w.shift i j hj] at e
  split at e <;> split at e <;> omega

namespace Net.Family
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}

structure Index (A : Family S) (k : C) where
  origin : (A.ring k).Pos

variable {k : C} {p : A.Slot} {i j : Nat}
namespace Index
variable (F : A.Index k)

def slot (i : Nat) : A.Slot := ⟨k,walk (A.ring k).next i F.origin⟩

@[simp] theorem own (i : Nat) : (F.slot i).1 = k := rfl
@[simp] theorem succ (i : Nat) : F.slot (i+1) = A.next (F.slot i) := rfl

theorem period (i : Nat) : F.slot ((A.ring k).n+i) = F.slot i := by
  unfold slot
  rw [walk_add,(A.ring k).period]

theorem reduce (i : Nat) : F.slot (i % (A.ring k).n) = F.slot i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hn := (A.ring k).size
    by_cases lt : i < (A.ring k).n
    · rw [Nat.mod_eq_of_lt lt]
    · rw [Nat.mod_eq_sub_mod (by omega),ih _ (by omega)]
      exact (F.period (i-(A.ring k).n)).symm.trans
        (congrArg F.slot (show (A.ring k).n+(i-(A.ring k).n) = i by omega))

theorem inj (hi : i < (A.ring k).n) (hj : j < (A.ring k).n)
    (eq : F.slot i = F.slot j) : i = j :=
  (A.ring k).shifts_inj F.origin hi hj (eq_of_heq (Sigma.mk.inj eq).2)

theorem all (hp : p.1 = k) : ∃ i, i < (A.ring k).n ∧ F.slot i = p := by
  obtain ⟨l,u⟩ := p
  change l = k at hp
  subst l
  obtain ⟨i,hi⟩ := (A.ring k).orbit F.origin u
  refine ⟨i % (A.ring k).n,Nat.mod_lt _ (by have := (A.ring k).size; omega),?_⟩
  rw [F.reduce]
  exact congrArg (Sigma.mk k) hi

theorem side (i : Nat) : (A.ring k).Side (A.node (F.slot i))
    (A.node (F.slot ((i+1)%(A.ring k).n))) := by
  rw [F.reduce]
  exact A.on_side _

theorem successor (hj : j < (A.ring k).n)
    (eq : A.next (F.slot i) = F.slot j) : j = (i+1)%(A.ring k).n := by
  refine F.inj hj (Nat.mod_lt _ (by omega)) ?_
  rw [F.reduce,←eq,F.succ]

end Index

/-- Numbering only needs the two rings, their types and their link
targets. The same local test applies to non-dense pairs at a root. -/
structure Panel (L : A.Long) where
  high : A.High
  a : C
  b : C
  ne : a ≠ b
  long_left : 5 ≤ (A.ring a).n
  long_right : 5 ≤ (A.ring b).n
  target : ∀ {p q : A.Slot}, p.1 = a → L.layout.link p q → q.1 = b
  back : ∀ {p q : A.Slot}, p.1 = b → L.layout.link p q → q.1 = a
  hue : ∀ {k : C}, k = a ∨ k = b → A.hue k = Hue.X
  clear : ∀ {p : A.Slot}, p.1 = a ∨ p.1 = b → ¬L.layout.mark p

namespace Panel
variable (K : Panel L) {x y z : V} {e : E} {T : G.State C}

def ofIndex (k : C) := k = K.a ∨ k = K.b
def area (x : V) := ∃ p : A.Slot, K.ofIndex p.1 ∧ A.node p = x

theorem first : K.ofIndex K.a := .inl rfl
theorem second : K.ofIndex K.b := .inr rfl

theorem from_node (h : K.ofIndex p.1) : K.area (A.node p) := ⟨_,h,rfl⟩
theorem index (h : K.area (A.node p)) : K.ofIndex p.1 := by
  obtain ⟨q,t,eq⟩ := h
  exact A.node_inj eq ▸ t

theorem from_on (h : K.ofIndex k) (m : (A.ring k).On x) : K.area x := by
  obtain ⟨i,rfl⟩ := m
  exact ⟨⟨k,i⟩,h,rfl⟩

theorem interior (h : K.ofIndex k) (m : (A.ring k).Has e) : G.Interior K.area e :=
  fun _ ix => K.from_on h ((A.ring k).has_on m ix)

theorem boundary (h : K.ofIndex p.1) (i : G.I (A.node p) e) (no : ¬G.Interior K.area e) :
    e = (A.ring p.1).spoke p.2 :=
  (A.ring p.1).out_edge _ i (fun m => no (K.interior h m))

theorem common (pt : A.Prepared T) : G.Common K.area T.f := by
  rintro x e ⟨p,h,rfl⟩ i no
  rw [K.boundary h i no,(pt.runs _).spoke_color,K.hue h]

theorem site : G.Site K.area := by
  constructor
  · rintro x ⟨p,h,rfl⟩
    refine ⟨(A.on_arm p).not_leaf,?_⟩
    rintro ⟨z,adj,leaf⟩
    rcases A.neighbors p adj with rfl|rfl|rfl
    · exact (A.on_arm _).not_leaf leaf
    · exact (A.on_arm _).not_leaf leaf
    · exact K.clear h leaf
  · rintro x e d ⟨p,h,rfl⟩ i j he hd
    exact (K.boundary h i he).trans (K.boundary h j hd).symm
  · rintro x y z ⟨p,h,rfl⟩ ⟨q,t,rfl⟩ no a b
    have arm : ∀ s : A.Slot, K.ofIndex s.1 → G.Adj (A.node s) z → z = A.out s := by
      intro s hs hsz
      rcases A.neighbors s hsz with rfl|rfl|rfl
      · exact False.elim (no (K.from_node (p := A.prev s) hs))
      · exact False.elim (no (K.from_node (p := A.next s) hs))
      · rfl
    apply Classical.byContradiction
    intro ne
    have nh := A.diff_type (A.on_arm p)
      (show (A.ring q.1).Arm (A.node q) (A.out p) from by
        rw [←arm p h a,arm q t b]
        exact A.on_arm q) ne
    exact nh ((K.hue h).trans (K.hue t).symm)

structure Numbering where
  I : A.Index K.a
  J : A.Index K.b

end Panel

namespace Duo
variable (K : Duo L)

abbrev n := (A.ring K.a).n
abbrev m := (A.ring K.b).n

def panel : Panel L :=
  ⟨K.high,K.a,K.b,K.ne,K.long_left,K.swap.long_left,K.target,K.swap.target,
    fun h => K.hue h,fun {p} h => (K.quiet (p := p) h).2⟩

theorem numbered : ∃ F : K.panel.Numbering, L.layout.link (F.I.slot 0) (F.J.slot 0) := by
  obtain ⟨⟨a,i⟩,⟨b,j⟩,ha,hb,h⟩ := K.part
  change a = K.a at ha
  change b = K.b at hb
  subst a b
  exact ⟨⟨⟨i⟩,⟨j⟩⟩,h⟩

end Duo
end Net.Family
end Network
