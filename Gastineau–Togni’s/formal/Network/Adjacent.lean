import Network.Exchange

/-! The one-step spacing rules, expressed at actual graph vertices. -/
namespace Network.Net.Family
open Hue

variable {V E C : Type} {G : Net V E} {S T : G.State C} (A : Family S)

def Mark (k : C) (x : V) := ∃ z, (A.ring k).Arm x z ∧ G.Leaf z
def Direct (k : C) (x : V) (l : C) :=
  k ≠ l ∧ ∃ z, (A.ring k).Arm x z ∧ (A.ring l).On z
def Shared (k : C) (x : V) (l : C) :=
  ∃ z y, (A.ring k).Arm x z ∧ (A.ring l).Arm y z ∧ x ≠ y

variable {A} {k l m : C} {x y z u v : V} {a b c : Hue} {e : E}

theorem Direct.hue (d : A.Direct k x l) : A.hue k = A.hue l := by
  obtain ⟨_,_,h,o⟩ := d
  exact A.same_type h o

theorem Shared.hue (d : A.Shared k x l) : A.hue k ≠ A.hue l := by
  obtain ⟨_,_,h,g,n⟩ := d
  exact A.diff_type h g n

theorem Shared.diff (d : A.Shared k x l) : k ≠ l :=
  fun eq => d.hue (congrArg A.hue eq)

theorem Mark.not_direct (m : A.Mark k x) (d : A.Direct k x l) : False := by
  obtain ⟨z,h,leaf⟩ := m
  obtain ⟨_,w,g,o⟩ := d
  exact A.leaf_out leaf _ (h.unique g ▸ o)

theorem Shared.not_direct (s : A.Shared k x l) (d : A.Direct k x m) : False := by
  obtain ⟨z,y,h,g,ne⟩ := s
  obtain ⟨_,w,j,o⟩ := d
  exact A.shared_out h g ne _ (h.unique j ▸ o)

theorem Shared.not_mark (s : A.Shared k x l) (d : A.Mark k x) : False := by
  obtain ⟨z,y,h,g,ne⟩ := s
  obtain ⟨w,j,leaf⟩ := d
  have lz : G.Leaf z := (h.unique j).symm ▸ leaf
  obtain ⟨e,p⟩ := h.adj
  obtain ⟨f,q⟩ := g.adj
  have eq := lz _ _ p.right q.right
  subst f
  exact ne (q.rev.unique p.rev)

theorem Direct.unique (d : A.Direct k x l) (d' : A.Direct k x m) : l = m := by
  obtain ⟨_,_,h,ol⟩ := d
  obtain ⟨_,_,g,om⟩ := d'
  exact A.owner ol ((h.unique g).symm ▸ om)

theorem Mark.offer (d : A.Mark k x) (h : A.hue k ≠ b) :
    A.Offer (fun _ => False) k x b := by
  obtain ⟨z,arm,leaf⟩ := d
  obtain ⟨e,j⟩ := arm.adj
  refine ⟨id,fun v => v = x ∨ v = z,.inl rfl,?_,?_⟩
  · rintro t (rfl | rfl)
    · exact .inl rfl
    · exact .inr (.inl ⟨A.leaf_out leaf,arm⟩)
  · intro T pt
    refine ⟨T,pt,⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩,?_⟩
    intro mx
    have he := arm.hue (pt.runs k) j
    exact Closed.edge T.proper j he mx (leaf.miss j.right he h)

theorem Direct.offer (d : A.Direct k x l) (h : A.hue k ≠ b) :
    A.Offer (fun t => t = l) k x b := by
  have lb : A.hue l ≠ b := d.hue ▸ h
  obtain ⟨ne,z,arm,on'⟩ := d
  obtain ⟨e,j⟩ := arm.adj
  refine ⟨ne,fun v => v = x ∨ v = z,.inl rfl,?_,?_⟩
  · rintro t (rfl | rfl)
    · exact .inl rfl
    · exact .inr (.inr ⟨l,rfl,on'⟩)
  · intro T pt
    obtain ⟨U,pu,_,mz,away⟩ := pt.at_position l on' lb
    exact ⟨U,pu,away.single,
      fun mx => Closed.edge U.proper j (arm.hue (pu.runs k) j) mx mz⟩

theorem Shared.offer (d : A.Shared k x l) :
    A.Offer (fun t => t = l) k x (A.hue l) := by
  have ne := d.diff
  have diff := d.hue
  obtain ⟨z,y,h,g,xy⟩ := d
  obtain ⟨e,j⟩ := h.adj
  obtain ⟨f,j'⟩ := g.adj
  refine ⟨ne,fun v => v = x ∨ v = z ∨ v = y,.inl rfl,?_,?_⟩
  · rintro t (rfl | rfl | rfl)
    · exact .inl rfl
    · exact .inr (.inl ⟨A.shared_out h g xy,h⟩)
    · exact .inr (.inr ⟨l,rfl,g.1⟩)
  · intro T pt
    obtain ⟨U,pu,_,my,away⟩ := pt.at_position l g.1 diff.symm
    exact ⟨U,pu,away.single,fun mx =>
      Closed.pair U.proper j j'.rev (h.hue (pu.runs k) j) (g.hue (pu.runs l) j') mx my⟩

theorem another (a : Hue) : ∃ b, a ≠ b := by
  cases a
  · exact ⟨Y,by decide⟩
  · exact ⟨Z,by decide⟩
  · exact ⟨X,by decide⟩

theorem Mark.no_mark (m : A.Mark k x) (s : (A.ring k).Side x y)
    (d : A.Mark k y) : False := by
  obtain ⟨b,hb⟩ := another (A.hue k)
  exact (m.offer hb).incompatible (d.offer (complete hb).2.1) s (complete hb) (fun _ h => h.elim)

theorem Mark.no_direct (m : A.Mark k x) (s : (A.ring k).Side x y)
    (d : A.Direct k y l) : False := by
  obtain ⟨b,hb⟩ := another (A.hue k)
  exact (m.offer hb).incompatible (d.offer (complete hb).2.1) s (complete hb) (fun _ h => h.elim)

theorem Mark.no_shared (p : A.Mark k x) (s : (A.ring k).Side x y)
    (q : A.Shared k y l) : False :=
  q.offer.incompatible (p.offer (complete q.hue).2.1) s.rev (complete q.hue) (fun _ _ h => h)

theorem Direct.no_shared (p : A.Direct k x m) (s : (A.ring k).Side x y)
    (q : A.Shared k y l) : False := by
  apply q.offer.incompatible (p.offer (complete q.hue).2.1) s.rev (complete q.hue)
  rintro _ rfl rfl
  exact q.hue p.hue

theorem Direct.same_adj (p : A.Direct k x l) (s : (A.ring k).Side x y)
    (q : A.Direct k y m) : l = m := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨b,hb⟩ := another (A.hue k)
  exact (p.offer hb).incompatible (q.offer (complete hb).2.1) s (complete hb)
    (fun _ i j => ne (i.symm.trans j))

theorem Shared.same_adj (p : A.Shared k x l) (s : (A.ring k).Side x y)
    (q : A.Shared k y m) : A.hue l = A.hue m := by
  apply Classical.byContradiction
  intro ne
  exact p.offer.incompatible q.offer s ⟨p.hue,q.hue,ne⟩
    (fun _ i j => ne (congrArg A.hue (i.symm.trans j)))

/-- A pair of links joining two adjacent pairs permits both changes
simultaneously, since the second hole can be prepared along its edge. -/
theorem no_square (ne : k ≠ l) (p : (A.ring k).Arm x u) (q : (A.ring k).Arm y v)
    (s : (A.ring k).Side x y) (t : (A.ring l).Side u v) : False := by
  obtain ⟨b,hb⟩ := another (A.hue k)
  have tr := complete hb
  have eq := A.same_type p t.onL
  obtain ⟨B,pb,j,mx,my,_⟩ := A.initial.at_edge k s tr
  obtain ⟨D,pd,_,mu,mv,away⟩ := pb.at_edge l t
    (show Tri (A.hue l) b (third (A.hue k) b) by rw [←eq]; exact tr)
  obtain ⟨d,jd⟩ := p.adj
  obtain ⟨w,jw⟩ := q.adj
  have first := Closed.edge D.proper jd (p.hue (pd.runs k) jd) (away.missing ne s.onL mx) mu
  have next := Closed.edge D.proper jw (q.hue (pd.runs k) jw) (away.missing ne s.onR my) mv
  have j' : G.Join x (D.hole k) y := by rw [away.hole k ne]; exact j
  apply D.two_changes j' (away.missing ne s.onL mx) (away.missing ne s.onR my)
    first next (.inl rfl) (.inl rfl)
  rintro z (rfl | rfl) (h | h)
  · exact s.ne h
  · exact ne (A.owner s.onL (h.symm ▸ t.onR))
  · exact ne (A.owner s.onR (h ▸ t.onL))
  · exact t.ne h

#print axioms no_square
#print axioms Shared.same_adj
end Network.Net.Family
