import Network.Contract

/-! Describe a replacement by three explicit legs. -/
namespace Network.Net

variable {V E : Type} (G : Net V E) (R : V → Prop)

structure Leg (e : E) (t : V) : Prop where
  start : ∃ y, R y ∧ G.I y e
  endpoint : ∀ x, ¬R x → G.I x e → x = t
  present : ¬R t → G.I t e

variable {G R} {x y z b : V} {e d s : E}

theorem Join.leg (j : G.Join x e y) (r : R x) : G.Leg R e y :=
  ⟨⟨x,r,j.left⟩,fun _ h i => (j.all i).resolve_left (fun he => h (he.symm ▸ r)),
    fun _ => j.right⟩

theorem Interior.leg (h : G.Interior R e) (i : G.I x e) (t : R y) : G.Leg R e y :=
  ⟨⟨x,h _ i,i⟩,fun _ r j => False.elim (r (h _ j)),fun r => False.elim (r t)⟩

structure Tripod (G : Net V E) (R : V → Prop) (b : V) (e d s : E)
    (x y z : V) : Prop where
  center : R b
  live : ∀ x, R x → G.Live x
  full : ∀ x, R x → ¬G.Leaf x
  distinct : e ≠ d ∧ e ≠ s ∧ d ≠ s
  tips : x ≠ y ∧ x ≠ z ∧ y ≠ z
  ne : x ≠ b ∧ y ≠ b ∧ z ≠ b
  first : G.Leg R e x
  second : G.Leg R d y
  third : G.Leg R s z
  covers : ∀ ⦃u t v⦄, ¬R u → G.I u t → R v → G.I v t → t = e ∨ t = d ∨ t = s

namespace Tripod
variable (T : G.Tripod R b e d s x y z)

noncomputable def tip (e d : E) (x y z : V) (t : E) : V := by
  classical
  exact if t = e then x else if t = d then y else z

include T
theorem part {t : E} (a : t = e ∨ t = d ∨ t = s) :
    (t = e ∧ tip e d x y z t = x) ∨ (t = d ∧ tip e d x y z t = y) ∨
    (t = s ∧ tip e d x y z t = z) := by
  obtain ⟨ed,es,ds⟩ := T.distinct
  rcases a with rfl | rfl | rfl <;> simp [tip,Ne.symm ed,Ne.symm es,Ne.symm ds]

theorem leg {t : E} (a : t = e ∨ t = d ∨ t = s) :
    G.Leg R t (tip e d x y z t) := by
  rcases T.part a with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;> rw [k,h]
  · exact T.first
  · exact T.second
  · exact T.third

noncomputable def fan : G.Fan R where
  b := b
  center := T.center
  live := T.live
  full := T.full
  arm t := t = e ∨ t = d ∨ t = s
  three := ⟨e,d,s,T.distinct.1,T.distinct.2.1,T.distinct.2.2,fun _ => .rfl⟩
  tip := tip e d x y z
  other := by
    intro t a
    obtain ⟨xb,yb,zb⟩ := T.ne
    have := T.part a
    grind
  inj := by
    intro u v h k eq
    obtain ⟨xy,xz,yz⟩ := T.tips
    have := T.part h
    have := T.part k
    grind
  origin := fun _ h => (T.leg h).start
  exit := by
    intro u t v h i r j
    have a := T.covers h i r j
    exact ⟨a,(T.leg a).endpoint u h i⟩
  enters := fun _ h => (T.leg h).present

theorem smaller (N : Catalog V) {v : V} (h : R v) (vb : v ≠ b)
    (vx : v ≠ x) (vy : v ≠ y) (vz : v ≠ z) :
    T.fan.graph.order N < G.order N := by
  apply T.fan.smaller N h vb
  intro t a
  change v ≠ tip e d x y z t
  have := T.part a
  grind

theorem star : T.fan.graph.Star b e d s :=
  ⟨T.fan.at_b.mpr (.inl rfl),T.fan.at_b.mpr (.inr (.inl rfl)),
   T.fan.at_b.mpr (.inr (.inr rfl)),T.distinct.1,T.distinct.2.1,T.distinct.2.2,
   fun _ => T.fan.at_b.mp⟩

theorem lastLeg : T.fan.graph.Join b s z := by
  have h : T.fan.arm s := .inr (.inr rfl)
  have j := T.fan.hub h
  have eq : T.fan.tip s = z := by
    change tip e d x y z s = z
    simp [tip,T.distinct.2.1.symm,T.distinct.2.2.symm]
  rw [eq] at j
  exact j

end Tripod
end Network.Net
