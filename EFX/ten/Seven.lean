/- The seven-good obstruction used with three choices of second priority.
   Lean 4.8.0, standard library. No enumeration or native_decide. -/
import Lean

namespace Seven
variable {G : Type}

/-- Three distinct goods and a fourth good left out of the two high
    triples. The second triple is the rest of the seven goods. -/
structure Pattern (G : Type) where
  a : G
  b : G
  c : G
  d : G
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  outside : ¬(d = a ∨ d = b ∨ d = c)

def Pattern.has (x : Pattern G) (g : G) : Prop :=
  g = x.a ∨ g = x.b ∨ g = x.c

def Pattern.sum (x : Pattern G) (v : G → Int) : Int :=
  v x.a + v x.b + v x.c

structure Row (G : Type) where
  v : G → Int
  total : Int
  cap : Int

def High (i : Row G) (x : Pattern G) : Prop :=
  i.cap < x.sum i.v ∧ i.cap < i.total - i.v x.d - x.sum i.v

/-- The displayed triple and all triples in its complement are low.
    In the seven-good setting the two quantifiers simply describe
    the same four complement triples in two ways. -/
def Low (i : Row G) (x : Pattern G) : Prop :=
  x.sum i.v ≤ i.cap ∧
  (∀ g, ¬ x.has g → i.total - i.v g - x.sum i.v ≤ i.cap) ∧
  (∀ a b c, a ≠ b → a ≠ c → b ≠ c →
    ¬ x.has a → ¬ x.has b → ¬ x.has c →
    i.v a + i.v b + i.v c ≤ i.cap)

theorem crosses {i : Row G} {x y : Pattern G} (h : High i x) (l : Low i y) :
    y.has x.d := by
  apply Classical.byContradiction
  intro hn
  have a := l.1
  have b := l.2.1 _ hn
  unfold High at h
  omega

theorem remaining {x : Pattern G} {g h : G}
    (hg : x.has g) (hh : x.has h) (ne : g ≠ h) :
    ∃ z, (z ≠ g ∧ z ≠ h) ∧
      (∀ b, x.has b ↔ b = g ∨ b = h ∨ b = z) ∧
      (∀ v : G → Int, x.sum v = v g + v h + v z) := by
  have ab := x.ab
  have ac := x.ac
  have bc := x.bc
  rcases hg with rfl|rfl|rfl <;> rcases hh with rfl|rfl|rfl
  all_goals try exact False.elim (ne rfl)
  all_goals
    first
    | refine ⟨x.a, ⟨?_,?_⟩, ?_, ?_⟩ <;> first
      | assumption
      | exact Ne.symm (by assumption)
      | simp only [Pattern.has, or_comm, or_left_comm, or_assoc, implies_true]
      | intro; unfold Pattern.sum; omega
    | refine ⟨x.b, ⟨?_,?_⟩, ?_, ?_⟩ <;> first
      | assumption
      | exact Ne.symm (by assumption)
      | simp only [Pattern.has, or_comm, or_left_comm, or_assoc, implies_true]
      | intro; unfold Pattern.sum; omega
    | refine ⟨x.c, ⟨?_,?_⟩, ?_, ?_⟩ <;> first
      | assumption
      | exact Ne.symm (by assumption)
      | simp only [Pattern.has, or_comm, or_left_comm, or_assoc, implies_true]
      | intro; unfold Pattern.sum; omega

/-- No three rows can have two disjoint high triples each with both
    other displayed triples and all triples disjoint from them low. -/
theorem obstruction (x y z : Pattern G) (i j k : Row G)
    (hi : High i x) (hj : High j y) (hk : High k z)
    (iy : Low i y) (iz : Low i z) (jx : Low j x) (jz : Low j z)
    (kx : Low k x) (ky : Low k y) : False := by
  have xd : ¬ x.has x.d := x.outside
  have yd : ¬ y.has y.d := y.outside
  have zd : ¬ z.has z.d := z.outside
  have xys := crosses hi iy
  have xzs := crosses hi iz
  have yxs := crosses hj jx
  have yzs := crosses hj jz
  have zxs := crosses hk kx
  have zys := crosses hk ky
  have xy : x.d ≠ y.d := fun e => yd (e ▸ xys)
  have xz : x.d ≠ z.d := fun e => zd (e ▸ xzs)
  have yz : y.d ≠ z.d := fun e => zd (e ▸ yzs)
  obtain ⟨a,na,ma,sa⟩ := remaining yxs zxs yz
  obtain ⟨b,_nb,mb,sb⟩ := remaining xys zys xz
  obtain ⟨c,nc,mc,sc⟩ := remaining xzs yzs xy
  have ha : a ≠ x.d := fun e => xd ((ma _).mpr (.inr (.inr e.symm)))
  have ab : a ≠ b := by
    intro e
    have h := hi.2
    have l := iy.2.1 _ yd
    rw [sa,e] at h
    rw [sb] at l
    omega
  have ac : a ≠ c := by
    intro e
    have h := hi.2
    have l := iz.2.1 _ zd
    rw [sa,e] at h
    rw [sc] at l
    omega
  have bc : b ≠ c := by
    intro e
    have h := hj.2
    have l := jz.2.1 _ zd
    rw [sb,e] at h
    rw [sc] at l
    omega
  have cy : ¬ y.has c := fun h =>
    ((mb c).mp h).elim nc.1 (fun q => q.elim
      (fun e => zd ((mc _).mpr (.inr (.inr e.symm)))) (Ne.symm bc))
  have ay : ¬ y.has a := fun h =>
    ((mb a).mp h).elim ha (fun q => q.elim na.2 ab)
  have az : ¬ z.has a := fun h =>
    ((mc a).mp h).elim ha (fun q => q.elim na.1 ac)
  -- The low triple {y.d,a,c} and the complement of z minus a
  -- are disjoint and have the same total as x's two high triples.
  have low₁ := iy.2.2 y.d a c (Ne.symm na.1) (Ne.symm nc.2) ac yd ay cy
  have low₂ := iz.2.1 _ az
  rw [sc] at low₂
  unfold High at hi
  omega

#print axioms Seven.obstruction
end Seven
