import Network.Assigned

/-! Orient every bridge away from a chosen vertex. Two distinct far
endpoints lie in distinct components after deleting the bridges. This
argument needs only cut closure and avoids constructing a quotient tree. -/
namespace Network.Subcubic
variable {V E : Type} {G : Subcubic V E} {P Q : V → Prop} {x y r : V} {d e : E}

structure Shore (G : Subcubic V E) (r : V) (d : E) (x : V) (P : V → Prop) : Prop where
  outside : ¬P r
  inside : P x
  edge : d ∈ G.row x
  bridge : G.Bridge d
  boundary : ∀ ⦃u v a⦄, a ∈ G.row u → a ∈ G.row v → P u → ¬P v → a = d ∧ u = x

def Chosen (G : Subcubic V E) (r x : V) := x = r ∨ ∃ d P, G.Shore r d x P

theorem incidence (i : d ∈ G.row x) (j : d ∈ G.row y) (ne : x ≠ y) :
    ∀ z, d ∈ G.row z → z = x ∨ z = y := by
  obtain ⟨u,v,_,_,_,all⟩ := G.ends d
  intro z k
  have := all x i
  have := all y j
  have := all z k
  grind

theorem shore_of (i : d ∈ G.row x) (j : d ∈ G.row y) (px : P x) (ny : ¬P y)
    (cut : ∀ ⦃u v a⦄, a ∈ G.row u → a ∈ G.row v → P u → ¬P v → a = d) (pr : ¬P r) :
    G.Shore r d x P := by
  refine ⟨pr,px,i,⟨P,⟨x,y,i,j,px,ny⟩,cut⟩,?_⟩
  intro u v a h k pu nv
  have eq := cut h k pu nv
  subst a
  exact ⟨rfl,(incidence i j (fun e => ny (e ▸ px)) u h).resolve_right (fun e => ny (e ▸ pu))⟩

theorem Bridge.orient (h : G.Bridge d) (r : V) : ∃ x P, G.Shore r d x P := by
  obtain ⟨P,⟨x,y,i,j,px,ny⟩,cut⟩ := h
  by_cases t : P r
  · refine ⟨y,fun z => ¬P z,shore_of j i ny (fun n => n px) ?_ (fun n => n t)⟩
    exact fun _ _ _ h k no yes => cut k h (Classical.byContradiction yes) no
  exact ⟨_,_,shore_of i j px ny cut t⟩

theorem PartOff.compl {S : E → Prop} (p : G.PartOff S P) : G.PartOff S (fun z => ¬P z) :=
  fun _ _ _ i j off nx y => nx (p j i off y)

theorem Shore.part (h : G.Shore r d x P) : G.PartOff G.Bridge P := by
  intro u v a i j ne pu
  apply Classical.byContradiction
  intro nv
  exact ne ((h.boundary i j pu nv).1.symm ▸ h.bridge)

theorem Shore.separate (conn : G.Connected) (h : G.Shore r d x P) (k : G.Shore r e y Q)
    (ne : x ≠ y) : ¬P y ∨ ¬Q x := by
  by_cases inP : P y
  · right
    intro qx
    have closed : ∀ ⦃u v⦄, G.Adj u v → P u ∨ Q u → P v ∨ Q v := by
      rintro u v ⟨a,i,j,_⟩ m
      apply Classical.byContradiction
      intro no
      have np := fun p => no (.inl p)
      have nq := fun q => no (.inr q)
      have both : P u ∧ Q u := by
        rcases m with p|q
        · exact ⟨p,(h.boundary i j p np).2.symm ▸ qx⟩
        exact ⟨(k.boundary i j q nq).2.symm ▸ inP,q⟩
      exact ne ((h.boundary i j both.1 np).2.symm.trans (k.boundary i j both.2 nq).2)
    exact (conn (fun z => P z ∨ Q z) ⟨_,.inl h.inside⟩ closed r).elim h.outside k.outside
  exact .inl inP

theorem chosen_assigned (conn : G.Connected)
    (atRoot : (G.row r).length ≤ 2 ∨ ∃ e, e ∈ G.row r ∧ G.Bridge e) :
    G.Assigned G.Bridge (G.Chosen r) := by
  intro x hx
  constructor
  · rcases hx with rfl | ⟨d,P,h⟩
    · exact atRoot
    exact .inr ⟨d,h.edge,h.bridge⟩
  intro y hy ne
  rcases hx with rfl|⟨d,P,h⟩ <;> rcases hy with rfl|⟨e,Q,k⟩
  · contradiction
  · exact ⟨_,k.part.compl,k.outside,fun a => a k.inside⟩
  · exact ⟨_,h.part,h.inside,h.outside⟩
  rcases h.separate conn k ne with ny|nx
  · exact ⟨_,h.part,h.inside,ny⟩
  exact ⟨_,k.part.compl,nx,fun a => a k.inside⟩

theorem specified_colors_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (bridge : G.Bridge d)
    {u : Paint E} (pu : G.Proper u) (opt : G.Optimal M u) :
    ∃ f, G.LinePacking f ∧ G.FullEnds f ∧ G.Optimal M f ∧
      (∀ e, G.Bridge e → f e = u e) ∧ G.Protected G.Bridge f ∧
      (∀ x, d ∈ G.row x → G.Avoid x f) ∧
      (∀ e, G.Bridge e → ∃ x, e ∈ G.row x ∧ G.Avoid x f) := by
  obtain ⟨r,_,_,ir,_⟩ := G.ends d
  have sel := chosen_assigned conn (r := r) (.inr ⟨_,ir,bridge⟩)
  obtain ⟨f,p,a,m,z,q,s⟩ := fixed_with_roots_from_table test N M conn ⟨_,bridge⟩ sel pu
    (Bridge.optimal (fun _ cut => cut) opt)
  refine ⟨f,p,a,m,z,q,?_,?_⟩
  · obtain ⟨x,P,h⟩ := bridge.orient r
    have ne : r ≠ x := fun eq => h.outside (eq.symm ▸ h.inside)
    intro y iy
    rcases incidence ir h.edge ne y iy with rfl|rfl
    · exact s _ (.inl rfl)
    exact s _ (.inr ⟨_,_,h⟩)
  intro e k
  obtain ⟨x,P,h⟩ := k.orient r
  exact ⟨_,h.edge,s _ (.inr ⟨_,_,h⟩)⟩

theorem specified_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (bridge : G.Bridge d) :
    ∃ f, G.LinePacking f ∧ G.FullEnds f ∧ G.Optimal M f ∧ G.Protected G.Bridge f ∧
      (∀ x, d ∈ G.row x → G.Avoid x f) ∧
      (∀ e, G.Bridge e → ∃ x, e ∈ G.row x ∧ G.Avoid x f) := by
  obtain ⟨f,pf,opt⟩ := G.minimum M
  obtain ⟨g,p,m,k,_,q,a,b⟩ := specified_colors_from_table test N M conn bridge pf opt
  exact ⟨g,p,m,k,q,a,b⟩

#print axioms specified_colors_from_table
#print axioms specified_from_table
end Network.Subcubic
