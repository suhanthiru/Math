/- A common exchange for the two priority positions.
   Arbitrary finite masks and monotone scores. There is no cardinality
   restriction on the available goods. Use with local/build on LEAN_PATH. -/
import Four
open Ten.Exchange Ten.Four
namespace Ten.Priority

/-- z is the singleton at s, B the old bundle of b. The compensation
    for p is L, inside C. J stays with the same recipient a throughout.
    U is a reserve disjoint from the three other parcels. -/
structure Data (s a p b : Row) (z J U C L B : Nat) : Prop where
  apart : Split z J U C
  atom : Atom z
  take : b B < b z
  either : s z < s C ∨ b B < b C
  sub : Under L C
  sj : Covers s z J
  sc : Covers s z C
  bj : Covers b B J
  bc : Covers b B C
  au : Covers a J U
  ac : Covers a J C
  pj : Covers p L J
  pc : Covers p L C
  high : p L < p U ∨ s z < s U ∨ b B < b U

def Result (s a p b : Row) (z J U C B : Nat) :=
  ∃ w y t, Fair s a p b w J y t ∧ (w = z ∨ s z < s w) ∧ b B < b t ∧
   Under w (z ||| U ||| C) ∧ Under y (z ||| U ||| C) ∧ Under t (z ||| U ||| C)

set_option maxHeartbeats 800000 in
theorem choose {s a p b : Row} {z J U C L B : Nat} (d : Data s a p b z J U C L B) :
    Result s a p b z J U C B := by
  obtain ⟨H,hu,over,lo⟩ := minimal (q:=U)
    (P:=fun h => p L < p h ∨ s z < s h ∨ b B < b h)
    ⟨U,Under.refl _,d.high⟩
  have pl : Covers p L H := fun k e =>
    Nat.le_of_not_lt fun hr => lo k e (Or.inl hr)
  have sl : Covers s z H := fun k e =>
    Nat.le_of_not_lt fun hr => lo k e (Or.inr (Or.inl hr))
  have bl : Covers b B H := fun k e =>
    Nat.le_of_not_lt fun hr => lo k e (Or.inr (Or.inr hr))
  have ah := d.au.sub hu
  have az := d.atom.safe a J
  have bz := Nat.le_of_lt d.take
  have c := d.apart.sub (Under.refl _) (Under.refl _) hu (Under.refl _)
  have l := d.apart.sub (Under.refl _) (Under.refl _) hu d.sub
  have uz : Under z (z ||| U ||| C) := (left_under z U).trans (left_under _ _)
  have uh : Under H (z ||| U ||| C) :=
    (hu.trans (right_under z U)).trans (left_under _ _)
  have uc : Under C (z ||| U ||| C) := right_under _ _
  have ul := d.sub.trans uc
  rcases over with hp | hs | hb
  · have lp := Nat.le_of_lt hp
    rcases d.either with sc | bc
    · have ls := Nat.le_of_lt sc
      have split : Split C J H z :=
        ⟨c.xz.symm,c.yz.symm,c.wz.symm,c.xy,c.wx.symm,c.wy.symm⟩
      refine ⟨C,H,z,?_,Or.inr sc,d.take,uc,uh,uz⟩
      exact ⟨split,d.sj.inc ls,sl.inc ls,d.atom.safe _ _,d.ac,ah,az,
         d.pc.inc lp,d.pj.inc lp,d.atom.safe _ _,d.bc.inc bz,d.bj.inc bz,bl.inc bz⟩
    · have lb := Nat.le_of_lt bc
      refine ⟨z,H,C,?_,Or.inl rfl,bc,uz,uh,uc⟩
      exact ⟨c,d.sj,sl,d.sc,az,ah,d.ac,
        d.atom.safe _ _,d.pj.inc lp,d.pc.inc lp,d.atom.safe _ _,d.bj.inc lb,bl.inc lb⟩
  · have ls := Nat.le_of_lt hs
    have split : Split H J L z :=
      ⟨l.xy.symm,l.yz,l.wy.symm,l.xz,l.wx.symm,l.wz.symm⟩
    refine ⟨H,L,z,?_,Or.inr hs,d.take,uh,ul,uz⟩
    exact ⟨split,d.sj.inc ls,(d.sc.sub d.sub).inc ls,d.atom.safe _ _,ah,d.ac.sub d.sub,az,
      pl,d.pj,d.atom.safe _ _,bl.inc bz,d.bj.inc bz,(d.bc.sub d.sub).inc bz⟩
  · have lb := Nat.le_of_lt hb
    have split : Split z J L H :=
      ⟨l.wx,l.wz,l.wy,l.xz,l.xy,l.yz.symm⟩
    refine ⟨z,L,H,?_,Or.inl rfl,hb,uz,ul,uh⟩
    exact ⟨split,d.sj,d.sc.sub d.sub,sl,az,d.ac.sub d.sub,ah,d.atom.safe _ _,d.pj,pl,
      d.atom.safe _ _,d.bj.inc lb,(d.bc.sub d.sub).inc lb⟩

#print axioms choose
end Ten.Priority
