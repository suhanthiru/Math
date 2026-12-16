/- Switching the agent just after a common first agent.
   The four coordinates below are in the order p, i, j, k.
   No restriction on the number of physical goods. -/
import Prices
open Ten.Exchange
namespace Ten.Four

structure Anchor (p i j k : Row) (P U z : Nat) : Prop where
  one : Atom z
  pU : Covers p P U
  iP : Covers i U P
  jP : Covers j z P
  jU : Covers j z U
  kP : Covers k z P
  kU : Covers k z U

/-- Keep the second agent at U. The first agent p keeps P or strictly gains. -/
def Switch (p i j k : Row) (P U : Nat) : Prop :=
  ∃ w y t, Fair p i j k w U y t ∧ (w = P ∨ p P < p w)

variable {p i j k : Row} {P U z Y M : Nat}

theorem handover (a : Anchor p i j k P U z)
    (split : Split P U z M) (pm : Covers p P M) (im : Covers i U M)
    (jm : Covers j z M) (km : Covers k M U) (kp : Covers k M P) :
    Switch p i j k P U :=
  ⟨P,z,M,⟨split,a.pU,a.one.safe _ _,pm,a.iP,a.one.safe _ _,im,
    a.jP,a.jU,jm,kp,km,a.one.safe _ _⟩,.inl rfl⟩

/- A first agent who objects to part of Y can take it. Agent k then
    takes P, and agent i retains the strict improvement U. -/
set_option maxHeartbeats 700000 in
theorem swap_first (a : Anchor p i j k P U z) (split : Split P U z Y)
    (iy : Covers i U Y) (high : k z < k Y) (inside : Under M Y)
    (pm : Covers p P M) (jm : Covers j z M) (km : Covers k M U) :
    Switch p i j k P U := by
  by_cases done : Covers k M P
  · exact handover a (split.sub (Under.refl _) (Under.refl _) (Under.refl _) inside)
      pm (iy.sub inside) jm km done
  let cut := min (k z) (k P)
  have cut_p : cut ≤ k P := Nat.min_le_right _ _
  have cut_z : cut ≤ k z := Nat.min_le_left _ _
  have floor : ∀ q, Proper q P → k q ≤ cut :=
    fun q hq => Nat.le_min.mpr ⟨a.kP q hq,k.mono hq.1⟩
  have past : k M < cut := Nat.lt_of_not_ge
    (fun le => done (fun q t => Nat.le_trans (floor q t) le))
  have ku : ∀ q, Proper q U → k q ≤ cut :=
    fun q t => Nat.le_trans (km q t) (Nat.le_of_lt past)
  let want := fun q => p P < p q ∨ j z < j q ∨ cut < k q
  obtain ⟨Z,zy,win,safe⟩ := minimal (q := Y) (P := want)
    ⟨Y,Under.refl _,Or.inr (Or.inr (Nat.lt_of_le_of_lt cut_z high))⟩
  have pz : Covers p P Z := fun q hq =>
    Nat.le_of_not_lt (fun lt => safe q hq (Or.inl lt))
  have jz : Covers j z Z := fun q hq =>
    Nat.le_of_not_lt (fun lt => safe q hq (Or.inr (Or.inl lt)))
  have kz : ∀ q, Proper q Z → k q ≤ cut := fun q hq =>
    Nat.le_of_not_lt (fun lt => safe q hq (Or.inr (Or.inr lt)))
  have iz := iy.sub zy
  have h := split.sub (Under.refl _) (Under.refl _) (Under.refl _) zy
  dsimp only [want] at win
  rcases win with forP | forJ | forK
  · have flip : Split Z U z P :=
      ⟨h.xz.symm,h.yz.symm,h.wz.symm,h.xy,h.wx.symm,h.wy.symm⟩
    have up := Nat.le_of_lt forP
    exact ⟨Z,z,P,⟨flip,a.pU.inc up,a.one.safe _ _,covers_of up,
      iz,a.one.safe _ _,a.iP,jz,a.jU,a.jP,
      fun q t => Nat.le_trans (kz q t) cut_p,fun q t => Nat.le_trans (ku q t) cut_p,
      a.one.safe _ _⟩,.inr forP⟩
  · have flip : Split P U Z z :=
      ⟨h.wx,h.wz,h.wy,h.xz,h.xy,h.yz.symm⟩
    have up := Nat.le_of_lt forJ
    exact ⟨P,Z,z,⟨flip,a.pU,pz,a.one.safe _ _,a.iP,iz,a.one.safe _ _,
      a.jP.inc up,a.jU.inc up,a.one.safe _ _,a.kP,a.kU,
      fun q t => Nat.le_trans (kz q t) cut_z⟩,.inl rfl⟩
  · have up := Nat.le_of_lt forK
    exact handover a h pz iz jz (fun q t => Nat.le_trans (ku q t) up)
      (fun q t => Nat.le_trans (floor q t) up)


/-- The high bundle V (or W) from the other priority order. -/
structure Offer (p i j k : Row) (P U z V : Nat) : Prop where
  pre : Apart P V
  fixed : Apart z V
  safe : Covers p P V
  enough : k z < k V
  lowI : i V ≤ i U
  lowJ : j V ≤ j z

variable {V W x y : Nat}

theorem separate (a : Anchor p i j k P U z) (v : Offer p i j k P U z V)
    (pu : Apart P U) (pz : Apart P z) (uz : Apart U z) (uv : Apart U V) :
    Switch p i j k P U :=
  handover a ⟨pu,pz,v.pre,uz,uv,v.fixed⟩ v.safe (covers_of v.lowI) (covers_of v.lowJ)
    (a.kU.inc (Nat.le_of_lt v.enough)) (a.kP.inc (Nat.le_of_lt v.enough))

theorem apart_join {u v w : Nat} (hu : Apart u v) (hw : Apart u w) : Apart u (v ||| w) := by
  intro g hg he
  rw [Nat.testBit_or,Bool.or_eq_true] at he
  exact he.elim (hu g hg) (hw g hg)

theorem atom_miss {x y : Nat} (h : Atom x) (n : ¬ Under x y) : Apart x y := by
  obtain ⟨g,hg,gx,out⟩ := missing n
  rw [h.hit hg gx]
  exact out

theorem inside_pair (ax : Atom x) (ay : Atom y) (h : ¬ Apart (x ||| y) V) :
    Under x V ∨ Under y V := by
  by_cases u : Under x V
  · exact .inl u
  · right
    apply Classical.byContradiction
    intro t
    exact h (apart_join (atom_miss ax u).symm (atom_miss ay t).symm).symm

theorem no_dup {q : Nat} (hq : Atom q) (sub : Under q V) (sub' : Under q W)
    (apart : Apart V W) : False := by
  have e := apart_mask.mp (apart.small sub sub')
  rw [under_and.mp (Under.refl q)] at e
  exact hq.1 e

set_option maxHeartbeats 1800000 in
theorem crossed (a : Anchor p i j k P (x ||| y) z)
    (v : Offer p i j k P (x ||| y) z V)
    (w : Offer p i j k P (x ||| y) z W)
    (pu : Apart P (x ||| y)) (pz : Apart P z) (uz : Apart (x ||| y) z)
    (vw : Apart V W) (hx : Atom x) (hy : Atom y) (xv : Under x V) (yw : Under y W)
    (le : k x ≤ k y) (ku : k (x ||| y) ≤ k z) (ka : Additive k) (ia : Additive i) :
    Switch p i j k P (x ||| y) := by
  obtain ⟨am,dx,eqx⟩ := Ten.Source.partition xv
  obtain ⟨an,dy,eqy⟩ := Ten.Source.partition yw
  let M := V ^^^ x
  let N := W ^^^ y
  have mn : Apart M N := vw.small am an
  have um : Apart (x ||| y) M :=
    (apart_join dx (vw.small am yw)).symm
  have un : Apart (x ||| y) N :=
    (apart_join (vw.small xv an).symm dy).symm
  have ex1 := ka dx
  have ex2 := ka dy
  have ei1 := ia dx
  have ei2 := ia dy
  rw [eqx] at ex1 ei1
  rw [eqy] at ex2 ei2
  have xy := vw.small xv yw
  have ku' := ka xy
  have iu' := ia xy
  have kc := ka mn
  have ic := ia mn
  have hi := v.lowI
  have hj := w.lowI
  have hv := v.enough
  have hw := w.enough
  have cy : Covers i (x ||| y) (M ||| N) := covers_of (by dsimp [M,N] at ic kc ⊢; omega)
  have better : k z < k (M ||| N) := by dsimp [M,N] at ic kc ⊢; omega
  have higher : k y ≤ k M := by dsimp only [M]; omega
  have mo : Covers k M (x ||| y) := by
    intro t ht
    rcases pair_part hx hy ht with h|h
    · exact Nat.le_trans (k.mono h) (Nat.le_trans le higher)
    · exact Nat.le_trans (k.mono h) higher
  have split : Split P (x ||| y) z (M ||| N) :=
    ⟨pu,pz,apart_join (v.pre.small (Under.refl P) am) (w.pre.small (Under.refl P) an),
     uz,apart_join um un,apart_join (v.fixed.small (Under.refl z) am)
     (w.fixed.small (Under.refl z) an)⟩
  exact swap_first a split cy better (left_under M N) (v.safe.sub am)
    ((covers_of v.lowJ).sub am) mo


theorem align (a : Anchor p i j k P (x ||| y) z)
    (v : Offer p i j k P (x ||| y) z V) (w : Offer p i j k P (x ||| y) z W)
    (pu : Apart P (x ||| y)) (pz : Apart P z) (uz : Apart (x ||| y) z)
    (vw : Apart V W) (hx : Atom x) (hy : Atom y) (xv : Under x V) (yw : Under y W)
    (ku : k (x ||| y) ≤ k z) (ka : Additive k) (ia : Additive i) :
    Switch p i j k P (x ||| y) := by
  rcases Nat.le_total (k x) (k y) with le|le
  · exact crossed a v w pu pz uz vw hx hy xv yw le ku ka ia
  · rw [swap x y] at a v w pu uz ku ⊢
    exact crossed a w v pu pz uz vw.symm hy hx yw xv le ku ka ia

/-- Two priority orders cannot have these high bundles if the first
    alternative U is a pair. The common first agent can keep or improve P. -/
theorem paired_switch (a : Anchor p i j k P (x ||| y) z)
    (v : Offer p i j k P (x ||| y) z V) (w : Offer p i j k P (x ||| y) z W)
    (pu : Apart P (x ||| y)) (pz : Apart P z) (uz : Apart (x ||| y) z)
    (vw : Apart V W) (hx : Atom x) (hy : Atom y)
    (ku : k (x ||| y) ≤ k z) (ka : Additive k) (ia : Additive i) :
    Switch p i j k P (x ||| y) := by
  by_cases sep : Apart (x ||| y) V
  · exact separate a v pu pz uz sep
  by_cases sep' : Apart (x ||| y) W
  · exact separate a w pu pz uz sep'
  rcases inside_pair hx hy sep with xv|yv <;> rcases inside_pair hx hy sep' with xw|yw
  · exact False.elim (no_dup hx xv xw vw)
  · exact align a v w pu pz uz vw hx hy xv yw ku ka ia
  · exact align a w v pu pz uz vw.symm hx hy xw yv ku ka ia
  · exact False.elim (no_dup hy yv yw vw)

#print axioms paired_switch

end Ten.Four
