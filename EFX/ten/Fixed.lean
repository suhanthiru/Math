/- Additional exchanges when the first bundle is fixed. -/
import Cross
open Ten.Exchange
namespace Ten.Four

theorem quiet_switch {p i j k : Row} {P U z Y : Nat}
    (a : Anchor p i j k P U z) (split : Split P U z Y)
    (pi : p Y ≤ p P) (ii : i Y ≤ i U) (high : k z < k Y) : Switch p i j k P U := by
  obtain ⟨Z,zy,win,safe⟩ := minimal (q := Y) (P := fun q => j z < j q ∨ k z < k q)
    ⟨Y,Under.refl _,Or.inr high⟩
  have pz := covers_of (Nat.le_trans (p.mono zy) pi)
  have iz := covers_of (Nat.le_trans (i.mono zy) ii)
  have jz : Covers j z Z := fun q hq => Nat.le_of_not_lt (fun lt => safe q hq (Or.inl lt))
  have kz : Covers k z Z := fun q hq => Nat.le_of_not_lt (fun lt => safe q hq (Or.inr lt))
  have h := split.sub (Under.refl _) (Under.refl _) (Under.refl _) zy
  rcases win with gain|gain
  · have flip : Split P U Z z := ⟨h.wx,h.wz,h.wy,h.xz,h.xy,h.yz.symm⟩
    have up := Nat.le_of_lt gain
    exact ⟨P,Z,z,⟨flip,a.pU,pz,a.one.safe _ _,a.iP,iz,a.one.safe _ _,
      a.jP.inc up,a.jU.inc up,a.one.safe _ _,a.kP,a.kU,kz⟩,.inl rfl⟩
  · exact handover a h pz iz jz (a.kU.inc (Nat.le_of_lt gain)) (a.kP.inc (Nat.le_of_lt gain))

/-- Exchange the two leftovers. The three equalities are the values of
    the two decompositions of each union of disjoint parcels. -/
theorem lower_leftover {p i j k : Row} {P U z Y T V W d e : Nat}
    (a : Anchor p i j k P U z) (split : Split P U z Y)
    (first : p T ≤ p P) (smaller : p d ≤ p e)
    (pp : p T + p d = p Y + p e)
    (ip : i V + i W = i U + i Y) (kp : k V + k W = k U + k Y)
    (iv : i V ≤ i U) (iw : i W ≤ i U)
    (kv : k z < k V) (kw : k z < k W) (ku : k U ≤ k z) : Switch p i j k P U :=
  quiet_switch a split (by omega) (by omega) (by omega)

/-- If a covers deletions from the fixed first bundle P at the value of
    z, the claimant of the second parcel must come second in priority.
    Both s and b improve, and p either keeps P or gains. -/
theorem earlier_second {s a b p : Row} {z A E P D : Nat}
    (i : Inputs s a b p z A E P D) (under : Covers a z P) :
    ∃ x y t, Fair s a b p A x y t ∧ s z < s A ∧ b z ≤ b y ∧ (t = P ∨ p P < p t) := by
  obtain ⟨B,bB,maxB⟩ := maximizer s b p a z P E
  have aA : Covers a B A := by
    intro q hq
    obtain ⟨k,hk,le⟩ := i.threshold q hq
    exact Nat.le_trans le (maxB k hk)
  have h := i.phys
  have gain := i.gain
  have gs := Nat.le_of_lt gain
  by_cases pass : Covers a B P
  · have flip : Split A B z P :=
      (show Split A E z P from ⟨h.xy,h.wx.symm,h.xz,h.wy.symm,h.yz,h.wz⟩).sub
        (Under.refl _) bB.1 (Under.refl _) (Under.refl _)
    exact ⟨B,z,P,
      ⟨flip,fun q t => Nat.le_trans (bB.2 q t).1 gs,i.single.safe _ _,i.sx.inc gs,
       aA,i.single.safe _ _,pass,i.ba,fun q t => (bB.2 q t).2.1,i.bx,
       i.pa,fun q t => (bB.2 q t).2.2,i.single.safe _ _⟩,
      gain,Nat.le_refl _,.inl rfl⟩
  have bz : a B ≤ a z := Nat.le_of_not_lt
    (fun gt => pass (under.inc (Nat.le_of_lt gt)))
  have bp : a B ≤ a P := Nat.le_of_not_lt
    (fun gt => pass (covers_of (Nat.le_of_lt gt)))
  have miss : ¬Low s b p z P D := by
    intro ld
    have bd := maxB D (ld.menu i.d)
    exact pass (fun q t => Nat.le_trans (Nat.le_of_lt (i.high q t)) bd)
  obtain ⟨H,hd,outside,minH⟩ := minimal (P := fun k => ¬Low s b p z P k)
    (q := D) ⟨D,Under.refl D,miss⟩
  have hH : Menu s b p z P E H :=
    ⟨hd.trans i.d,fun j t => Classical.byContradiction (minH j t)⟩
  have sh := Nat.le_trans (s.mono hd) i.sd
  have ah := maxB H hH
  by_cases up : p P < p H
  · have flip : Split A P z H :=
      (show Split A P z E from ⟨h.xz,h.wx.symm,h.xy,h.wz.symm,h.yz.symm,h.wy⟩).sub
        (Under.refl _) (Under.refl _) (Under.refl _) hH.1
    have ph := Nat.le_of_lt up
    exact ⟨P,z,H,⟨flip,i.sx.inc gs,i.single.safe _ _,covers_of (Nat.le_trans sh gs),
      aA.inc bp,i.single.safe _ _,covers_of (Nat.le_trans ah bp),
      i.ba,i.bx,fun q t => (hH.2 q t).2.1,i.pa.inc ph,covers_of ph,i.single.safe _ _⟩,
      gain,Nat.le_refl _,.inr up⟩
  · have flip : Split A z H P :=
      (show Split A z E P from ⟨h.wx.symm,h.xy,h.xz,h.wy,h.wz,h.yz⟩).sub
        (Under.refl _) (Under.refl _) hH.1 (Under.refl _)
    have bh : b z ≤ b H := Nat.le_of_not_lt
      (fun gt => outside ⟨sh,Nat.le_of_lt gt,Nat.le_of_not_lt up⟩)
    exact ⟨z,H,P,⟨flip,i.single.safe _ _,covers_of (Nat.le_trans sh gs),i.sx.inc gs,
      aA.inc bz,covers_of (Nat.le_trans ah bz),under,i.ba.inc bh,i.single.safe _ _,
      i.bx.inc bh,i.pa,i.single.safe _ _,covers_of (Nat.le_of_not_lt up)⟩,
      gain,bh,.inl rfl⟩

#print axioms lower_leftover
#print axioms earlier_second
end Ten.Four
