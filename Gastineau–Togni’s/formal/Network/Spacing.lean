import Network.Switch

/-! Two-step spacing and transfer. The proof here does not require
maximization of the ranks. -/
namespace Network.Net.Family

open Hue
variable {V E C : Type} {G : Net V E} {S T U : G.State C}
    {A : Family S} {B : Family U} {k l m : C} {x y z u v : V} {a b c : Hue} {e : E}

/-- The old arm from the unchanged target is enough to certify the new
shared center. The general incidence proof then puts it off every ring. -/
theorem Turn.creates_shared (h : A.Turn B k x y b) (s : (A.ring k).Side y z)
    (xz : x ≠ z) (d : A.Direct k z l) (f : A.Stable B l) : B.Shared k y l := by
  obtain ⟨kl,u,arm,on'⟩ := d
  have yu : y ≠ u := fun eq => kl (A.owner s.onL (eq.symm ▸ on'))
  have newArm : (B.ring l).Arm u z := by
    rw [f.1]
    exact A.other_arm arm on'
  exact ⟨z,u,h.bend z xz s,newArm,yu⟩

theorem Direct.same_two (p : A.Direct k x l) (s : (A.ring k).Apart x z)
    (q : A.Direct k z m) : l = m := by
  obtain ⟨b,hb⟩ := another (A.hue k)
  obtain ⟨xz,y,xy,yz⟩ := s
  obtain ⟨U,B,turn,p',_,_,fix⟩ := p.turn xy hb
  apply Classical.byContradiction
  intro ne
  exact p'.no_shared turn.side
    (turn.creates_shared yz xz q (fix m q.1.symm (Ne.symm ne)))

theorem Mark.two_direct (p : A.Mark k x) (s : (A.ring k).Apart x z)
    (q : A.Direct k z m) : False := by
  obtain ⟨b,hb⟩ := another (A.hue k)
  obtain ⟨xz,y,xy,yz⟩ := s
  obtain ⟨U,B,turn,p',fix,_⟩ := p.turn xy hb
  exact p'.no_shared turn.side
    (turn.creates_shared yz xz q (fix m q.1.symm))

theorem Mark.no_two (p : A.Mark k x) (s : (A.ring k).Apart x z)
    (q : A.Mark k z) : False := by
  obtain ⟨b,hb⟩ := another (A.hue k)
  let c := third (A.hue k) b
  have tri : Tri b (A.hue k) c := (complete hb).rotate.flip
  obtain ⟨xz,y,xy,yz⟩ := s
  obtain ⟨U,B,turn,p',fix,keep⟩ := p.turn xy hb
  have arm := turn.bend z xz yz
  obtain ⟨v,qv,leaf⟩ := q
  obtain ⟨e,j⟩ := qv.adj
  have he := keep z v e xz.symm qv j
  have outside : B.Outside z := by
    intro l on'
    by_cases eq : l = k
    · subst l
      have no : U.f e ≠ some (B.hue k) := by rw [turn.hue,he]; simp [hb]
      exact (B.ring k).on_not_leaf (Ring.to_side (B.runs k) on' j no).onR leaf
    · rw [(fix l eq).1] at on'
      exact eq (A.owner on' qv.1)
  have t : Tri (B.hue k) c (A.hue k) := by rw [turn.hue]; exact tri.flip
  obtain ⟨T,pt,gap,mx,my,_⟩ := B.initial.at_edge k turn.side t
  obtain ⟨w,mw,lf⟩ := p'
  obtain ⟨d,jd⟩ := mw.adj
  obtain ⟨g,jg⟩ := arm.adj
  have first := Closed.edge T.proper jd (mw.hue (pt.runs k) jd) mx
    (lf.miss jd.right (mw.hue (pt.runs k) jd) t.1)
  have free : ∀ l, ¬(B.ring l).Has e := fun l h =>
    outside l ((B.ring l).has_on h j.left)
  have col := (pt.external e free).trans he
  have second := Closed.pair T.proper jg j (arm.hue (pt.runs k) jg) col my
    (leaf.miss j.right col t.2.1.symm)
  have wz : w ≠ z := fun eq => arm.not_leaf
    (by
      have hz : G.Leaf z := eq ▸ lf
      have eg := hz e g j.left jg.right
      subst g
      have yv := j.unique jg.rev
      exact yv.symm ▸ leaf)
  have wv : w ≠ v := by
    intro eq
    subst v
    have ed := lf _ _ j.right jd.right
    subst e
    exact xz (j.rev.unique jd.rev)
  apply T.two_changes gap mx my first second (.inl rfl) (.inl rfl)
  rintro r (rfl | rfl) (h | h | h)
  · exact xy.ne h
  · exact xz h
  · exact mw.not_leaf (h.symm ▸ leaf)
  · exact arm.not_leaf (h ▸ lf)
  · exact wz h
  · exact wv h

/-- Consecutive contacts with distinct supporting cycles. The type
restriction in the paper follows from adjacency, but is unnecessary in
this implication. -/
theorem transfer {d p : V} (s : (A.ring k).Side x y)
    (xu : (A.ring k).Arm x u) (du : (A.ring l).Arm d u) (xd : x ≠ d)
    (q : A.Shared k y m) (lm : l ≠ m) (ap : (A.ring l).Apart d p) :
    ¬ A.Mark l p ∧ ∀ n, A.Direct l p n → n = m := by
  have kl := A.diff_cycle xu du xd
  obtain ⟨U,B,turn,_,_,fix⟩ := q.turn s.rev
  have keep := (fix l kl.symm lm).1
  have newlink : B.Direct l d k := by
    refine ⟨kl.symm,u,?_,(turn.across u xu).onR⟩
    rw [keep]
    exact du
  have ap' : (B.ring l).Apart d p := by rw [keep]; exact ap
  constructor
  · rintro ⟨z,h,hz⟩
    have marked : B.Mark l p := ⟨z,by rw [keep]; exact h,hz⟩
    exact marked.two_direct ap'.rev newlink
  · intro n direct
    have nk : n ≠ k := fun eq => A.diff_type xu du xd
      ((congrArg A.hue eq.symm).trans direct.hue.symm)
    apply Classical.byContradiction
    intro nm
    have fixed := (fix n nk nm).1
    obtain ⟨ln,z,h,hz⟩ := direct
    have old : B.Direct l p n :=
      ⟨ln,z,by rw [keep]; exact h,by rw [fixed]; exact hz⟩
    exact nk (old.same_two ap'.rev newlink)

#print axioms transfer
#print axioms Mark.no_two
end Network.Net.Family
