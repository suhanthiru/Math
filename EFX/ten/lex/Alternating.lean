/- Mask proofs of the three exchanges in the alternating four-cycle lemma.
   No bound on the masks, the number of goods or the size of the sources.
   The obstruction at the later source is the one proved in Lemma 5. -/
import Prices

open Ten.Exchange Ten.Four
namespace Ten.Alternate

theorem unite {x y z : Nat} (a : Apart x z) (b : Apart y z) : Apart (x ||| y) z := by
  intro k e u
  rw [Nat.testBit_or] at e
  exact (Ten.Semantics.eitherB e).elim (fun q => a k q u) (fun q => b k q u)

theorem pair_ok {u : Row} {m x y : Nat} (a : Atom x) (b : Atom y)
    (lx : u x ≤ u m) (ly : u y ≤ u m) : Covers u m (x ||| y) := by
  intro w hw
  rcases pair_part a b hw with sx | sy
  · exact Nat.le_trans (u.mono sx) lx
  · exact Nat.le_trans (u.mono sy) ly

/-- The variables z,A,T,B are the old bundles in order s,A,t,B.
    T = g+h, P = r+f, Q = q+f. The two claims are P and Q. -/
structure Data (s a t b : Row) (z A B g h r q f : Nat) : Prop where
  old : Fair s a t b z A (g ||| h) B
  rz : Under r A
  qb : Proper q B
  freeS : Apart f z
  freeA : Apart f A
  freeT : Apart f (g ||| h)
  freeB : Apart f B
  one : Atom z
  first : Atom g
  other : Atom h
  label : Atom f
  diff : Apart g h
  addT : Additive t
  smallG : t f < t g
  smallH : t f < t h
  st : s z < s (r ||| f)
  atg : a A < a (g ||| h)
  tt : t (g ||| h) < t (q ||| f)
  bz : b B < b z
  forbidden : t (r ||| f) ≤ t (g ||| h)
  pa : Covers a A (r ||| f)
  pb : Covers b B (r ||| f)
  pt : Covers t (g ||| h) (r ||| f)
  qs : Covers s z (q ||| f)
  qa : Covers a A (q ||| f)

variable {s a t b : Row} {z A B g h r q f : Nat}
variable (d : Data s a t b z A B g h r q f)

theorem high :
    t r < t q ∧ t f < t q ∧ t g < t q ∧ t h < t q := by
  have qf := d.addT (d.freeB.symm.small d.qb.1 (Under.refl _))
  have rf := d.addT (d.freeA.symm.small d.rz (Under.refl _))
  have gh := d.addT d.diff
  have a := d.smallG
  have b := d.smallH
  have c := d.tt
  have e := d.forbidden
  omega

theorem automatic (rOne : Atom r) : Covers t q (r ||| f) := by
  have u := high d
  exact pair_ok rOne d.label (Nat.le_of_lt u.1) (Nat.le_of_lt u.2.1)

theorem physical : Split (r ||| f) (g ||| h) q z := by
  have u := d.old.split
  exact ⟨unite (u.xy.small d.rz (Under.refl _)) d.freeT,
    unite (u.xz.small d.rz d.qb.1) (d.freeB.small (Under.refl _) d.qb.1),
    unite (u.wx.symm.small d.rz (Under.refl _)) d.freeS,
    u.yz.small (Under.refl _) d.qb.1,u.wy.symm,u.wz.symm.small d.qb.1 (Under.refl _)⟩

theorem loseT (cut : Covers t q (r ||| f)) :
    Fair s a t b (r ||| f) (g ||| h) q z ∧
      s z < s (r ||| f) ∧ a A < a (g ||| h) ∧ b B < b z := by
  have u := d.old
  have hs := Nat.le_of_lt d.st
  have ha := Nat.le_of_lt d.atg
  have hb := Nat.le_of_lt d.bz
  have l := high d
  refine ⟨?_,d.st,d.atg,d.bz⟩
  exact ⟨physical d, u.sy.inc hs, (u.sz.sub d.qb.1).inc hs, d.one.safe _ _,
    d.pa.inc ha, (u.az.sub d.qb.1).inc ha, d.one.safe _ _,
    cut, pair_ok d.first d.other (Nat.le_of_lt l.2.2.1) (Nat.le_of_lt l.2.2.2),
    d.one.safe _ _,d.pb.inc hb,u.py.inc hb,covers_of (Nat.le_trans (b.mono d.qb.1) hb)⟩

theorem loseB (beats : b A < b g) (parcel : b (q ||| f) < b g) :
    Fair s a t b z A (q ||| f) g ∧ t (g ||| h) < t (q ||| f) := by
  have u := d.old
  have gt := left_under g h
  have gj := d.freeT.small (Under.refl _) gt
  have spl : Split z A (q ||| f) g :=
    ⟨u.split.wx,
     (unite (u.split.wz.symm.small d.qb.1 (Under.refl _)) d.freeS).symm,
     u.split.wy.small (Under.refl _) gt,
     (unite (u.split.xz.symm.small d.qb.1 (Under.refl _)) d.freeA).symm,
     u.split.xy.small (Under.refl _) gt,
     unite (u.split.yz.symm.small d.qb.1 gt) gj⟩
  exact ⟨⟨spl,u.sx,d.qs,d.first.safe _ _,u.aw,d.qa,d.first.safe _ _,
    d.one.safe _ _,u.bx.inc (Nat.le_of_lt d.tt),d.first.safe _ _,
    d.one.safe _ _,covers_of (Nat.le_of_lt beats),covers_of (Nat.le_of_lt parcel)⟩,d.tt⟩

theorem loseA (qOne : Atom q) (beats : a B < a g)
    (parcel : a (r ||| f) < a g) (better : a h ≤ a g) :
    Fair s a t b (r ||| f) g (q ||| h) z ∧
      s z < s (r ||| f) ∧ t (g ||| h) < t (q ||| h) ∧ b B < b z := by
  have u := d.old
  have o := physical d
  have gt := left_under g h
  have ht := right_under g h
  have qh := o.xy.symm.small (Under.refl _) ht
  have gain : t (g ||| h) < t (q ||| h) := by
    rw [d.addT d.diff,d.addT qh]
    exact Nat.add_lt_add_right (high d).2.2.1 _
  have hp : Proper h (g ||| h) := by
    refine ⟨ht,fun eq => ?_⟩
    rw [← eq] at gt
    apply d.first.1
    exact Nat.eq_of_testBit_eq (fun i => by
      cases e : g.testBit i
      · simp
      · exact False.elim (d.diff i e (gt i e)))
  have hs := Nat.le_of_lt d.st
  have hb := Nat.le_of_lt d.bz
  have spl : Split (r ||| f) g (q ||| h) z :=
    ⟨o.wx.small (Under.refl _) gt,
      (unite o.wy.symm (o.wx.symm.small ht (Under.refl _))).symm,o.wz,
      (unite (o.xy.symm.small (Under.refl _) gt) d.diff.symm).symm,
      o.xz.small gt (Under.refl _),unite o.yz (o.xz.small ht (Under.refl _))⟩
  refine ⟨?_,d.st,gain,d.bz⟩
  exact ⟨spl,d.first.safe _ _,
    (pair_ok qOne d.other (u.sz q d.qb) (u.sy h hp)).inc hs,d.one.safe _ _,
    covers_of (Nat.le_of_lt parcel),pair_ok qOne d.other
      (Nat.le_trans (a.mono d.qb.1) (Nat.le_of_lt beats)) better,d.one.safe _ _,
    d.pt.inc (Nat.le_of_lt gain),d.first.safe _ _,d.one.safe _ _,
    d.pb.inc hb,d.first.safe _ _,
    (pair_ok qOne d.other (b.mono d.qb.1) (u.py h hp)).inc hb⟩

#print axioms high
#print axioms automatic
#print axioms loseT
#print axioms loseA
#print axioms loseB
end Ten.Alternate
