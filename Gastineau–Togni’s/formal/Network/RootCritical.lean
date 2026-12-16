import Network.RootFinish
import Network.RootShort

/-! A minimal failure with a specified pendant edge, compared at the
same vertex and edge types throughout the induction. -/
namespace Network.Net
variable {V E C : Type} {G : Net V E} {S : G.State C}
  {R : V → Prop} {M : Catalog E} {N : Catalog V} {x y : V} {e : E} {f g : Paint E}

namespace Fan
variable (F : G.Fan R)

theorem proj_root (pe : G.Pendant x e) : F.graph.Pendant (F.proj x) e := by
  obtain ⟨z,j,l⟩ := pe.tip
  have oz : ¬R z := fun rz => F.full z rz l
  refine ⟨z,?_,F.leaf oz l⟩
  by_cases r : R x
  · rw [F.pin r]
    exact F.cross r oz j.left j.right
  rw [F.same r]
  exact ⟨(F.outside r).mpr j.left,(F.outside oz).mpr j.right,j.ne⟩

theorem proj_away (a : F.graph.Away (F.proj x) (F.proj y)) : G.Away x y :=
  ⟨fun eq => a.1 (congrArg F.proj eq),fun adj => (F.proj_adj adj).elim a.1 a.2⟩

theorem lift_avoid (avoid : F.graph.Avoid (F.proj x) f)
    (keep : ∀ d, g d = none → G.Interior R d → ∀ y, G.I y d → G.Away x y)
    (agree : ∀ d, g d = none → ¬G.Interior R d → f d = none) :
    G.Avoid x g := by
  intro d hd y i
  by_cases r : G.Interior R d
  · exact keep _ hd r _ i
  exact F.proj_away (avoid (agree _ hd r) _ (F.edge r i))

end Fan


theorem RootReserved.use (R : G.RootReserved M x) (pf : G.Proper f) :
    ∃ h, G.Packing h ∧ M.cost h ≤ M.cost f ∧ G.Avoid x h ∧
      (M.cost f ≤ M.cost h → G.Pinned f h) := by
  by_cases mf : G.Minimum M f
  · obtain ⟨h,p,b,keep,a⟩ := R _ mf
    exact ⟨h,p,b.2 _ pf,a,fun _ => keep⟩
  obtain ⟨u,mu⟩ := G.minimum M
  obtain ⟨h,p,b,_,a⟩ := R _ mu
  refine ⟨h,p,b.2 _ pf,a,?_⟩
  exact fun low => False.elim (mf ⟨pf,fun v pv => Nat.le_trans low (b.2 _ pv)⟩)

structure RootCritical (G : Net V E) (N : Catalog V) (M : Catalog E)
    (x : V) (e : E) (f : Paint E) : Prop where
  conn : G.Connected
  root : G.Pendant x e
  input : G.Minimum M f
  fail : ¬G.RootSolution M x f
  small : ∀ K : Net V E, ∀ y, K.Connected → K.Pendant y e →
    K.order N < G.order N → K.RootReserved M y

namespace RootCritical

theorem smaller (B : G.RootCritical N M x e f) (F : G.Fan R)
    (sm : F.graph.order N < G.order N) :
    F.graph.RootReserved M (F.proj x) :=
  B.small _ _ (F.connected B.conn) (F.proj_root B.root) sm

theorem good (B : G.RootCritical N M x e f) : ¬G.Exceptional := by
  obtain ⟨z,j,l⟩ := B.root.tip
  exact fun h => h.no_leaf B.conn ⟨_,j.right⟩ l

theorem transfer (B : G.RootCritical N M x e f) (mg : G.Minimum M g) (keep : G.Pinned f g) :
    G.RootCritical N M x e g := by
  refine ⟨B.conn,B.root,mg,?_,B.small⟩
  rintro ⟨u,pu,mu,z,a⟩
  exact B.fail ⟨u,pu,mu,keep.trans z,a⟩

theorem no_triangle (B : G.RootCritical N M x e f) (T : G.Triangle)
    (pf : T.reduced.Proper g) (le : M.cost g ≤ M.cost f) (keep : G.Pinned f g) : False := by
  obtain ⟨u,pu,cu,au,pin⟩ := (B.smaller T.fan (T.smaller N)).use pf
  obtain ⟨v,pv,cv,eq,same⟩ := T.lift_details M pu
  have lower := B.input.2 _ pv.1
  have k := pin (by omega)
  refine B.fail ⟨v,pv,B.input.same_cost pv.1 (by omega),keep.trans (Pinned.trans ?_ eq),?_⟩
  · intro y d i l
    have out := T.leaf_out l
    exact k ((T.fan.outside out).mpr i) (T.fan.leaf out l)
  apply T.fan.lift_avoid au
  · exact fun d hd r => False.elim ((same d hd).1 r)
  exact fun d hd _ => (same d hd).2

theorem long (B : G.RootCritical N M x e S.f) (A : Family S)
    (bound : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f) : A.Long := by
  refine (A.long_or_triangle M bound).resolve_right ?_
  rintro ⟨D,u,pu,le,keep⟩
  exact B.no_triangle D pu le keep

theorem big (B : G.RootCritical N M x e S.f) (A : Family S)
    (bound : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f)
    (k : C) (onx : (A.ring k).On x) : 5 ≤ (A.ring k).n := by
  apply Classical.byContradiction
  intro short
  obtain ⟨z,_,arm,l⟩ := B.root.arm onx
  obtain ⟨T,w,pw,le,keep⟩ := A.marked_triangle M bound k short
    (show A.Mark k x from ⟨z,arm,l⟩)
  exact B.no_triangle T pw le keep

/-- Put the distinguished pendant color last by one global permutation.
The same transposition on the result restores all pinned colors. -/
theorem normalize (B : G.RootCritical N M x e f) :
    ∃ g, G.RootCritical N M x e g ∧ g e = some Hue.Z := by
  obtain ⟨a,he⟩ := B.root.ordinary B.input.state
  change f e = some a at he
  let rename := fun (u : Paint E) (d : E) => (u d).map (Hue.swap a Hue.Z)
  have legal {u : Paint E} (p : G.Proper u) : G.Proper (rename u) := by
    intro y d t c i j h k
    obtain ⟨b,hb,q⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨z,hz,s⟩ := Option.map_eq_some_iff.mp k
    exact p i j hb (hz.trans (congrArg some (Hue.swap_inj _ _ (s.trans q.symm))))
  have cost (u : Paint E) : M.cost (rename u) = M.cost u := by
    simp [Catalog.cost,Catalog.blanks,rename]
  refine ⟨rename f,⟨B.conn,B.root,
    B.input.same_cost (legal B.input.1) (Nat.le_of_eq (cost _)),?_,B.small⟩,by simp [rename,he]⟩
  rintro ⟨g,pg,mg,pin,ag⟩
  refine B.fail ⟨rename g,⟨legal pg.1,?_⟩,mg.same_cost (legal pg.1) (Nat.le_of_eq (cost _)),?_,?_⟩
  · intro d hd y i
    obtain ⟨s,t,h⟩ := pg.2 _ (Option.map_eq_none_iff.mp hd) _ i
    exact ⟨s,t,fun k hk => h k (Option.map_eq_none_iff.mp hk)⟩
  · intro y d i l
    have h := pin i l
    unfold rename at *
    rw [h]
    simp [Option.map_map,Function.comp_def]
  · exact fun _ h => ag (Option.map_eq_none_iff.mp h)

#print axioms normalize
end RootCritical
end Network.Net
