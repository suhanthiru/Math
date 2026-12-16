import Selection.Sparse

/-! Assemble the choices and check all possible conflicts. -/
namespace Selection.Board

variable {V C : Type} {b : Board V C}

/-- No link from a selected endpoint reaches a lower bound violation on
its partner. This is directional, so both directions must be checked. -/
def LinkSafe (b : Board V C) (g : C → V) (e : V) :=
  ∀ x y, b.Hit e x → b.link x y → ¬ b.Near (g (b.own y)) y

def CenterSafe (b : Board V C) (g : C → V) (e : V) :=
  ∀ x y, b.Hit e x → b.meet x y → ¬ b.Hit (g (b.own y)) y

structure SparseSolution (b : Board V C) (g : C → V) : Prop where
  correct : ∀ c, ¬b.Dense c → b.own (g c) = c ∧ b.Clear (g c)
  link : ∀ c, ¬b.Dense c → ∀ x y, b.Hit (g c) x → b.link x y →
    ¬b.Dense (b.own y) ∧ ¬b.Near (g (b.own y)) y
  center : ∀ c, ¬b.Dense c → b.CenterSafe g (g c)

namespace Policy
variable (P : b.Policy) (R : b.Requests)

theorem upper {g : C → V} {c d : C} {x y : V} (hx : b.Hit (g c) x) (xy : b.meet x y)
    (hy : b.Hit (g d) y) (lo : b.rk y < b.rank c)
    (gc : P.Good R g c (g c)) (gd : P.Good R g d (g d)) (r : b.Rules) : False := by
  have oy := (b.hit_own hy).trans gd.1
  rcases gc.2.2.2 with ⟨fc,ec⟩ | ⟨_,_,ok⟩
  · have bl : P.Block y := ⟨c,fc,x,ec ▸ hx,r.meet_sym xy⟩
    rcases gd.2.2.2 with ⟨fd,_⟩ | ⟨_,_,ok⟩
    · have ry : b.rk y = 2 := by simp [rk,oy,b.forced_top r fd]
      have ub := b.bound c
      omega
    · exact (ok _ _ hy (r.meet_sym xy)).1 bl
  · have no := (ok _ _ hx xy).2 lo
    rw [oy] at no
    exact no hy

theorem sparse (r : b.Rules) {g : C → V} (ok : P.Through R 3 g) :
    b.SparseSolution g := by
  have good : ∀ c, ¬b.Dense c → P.Good R g c (g c) :=
    fun c => ok c (Nat.lt_succ_of_le (b.bound c))
  have ac : ∀ c, b.Forced c → g c = P.f c := by
    intro c fc
    rcases (good c (b.forced_sparse r fc)).2.2.2 with h | h
    · exact h.2
    · exact False.elim (h.1 fc)
  refine ⟨fun c s => ⟨(good c s).1,(good c s).2.1⟩,?_,?_⟩
  · intro c s x y hx xy
    rcases (good c s).2.2.2 with ⟨fc,ec⟩ | ⟨_,pl,_⟩
    · rw [ec] at hx
      rcases P.safe c fc with pl | guard
      · exact False.elim ((pl x hx).1 ⟨y,xy⟩)
      · obtain ⟨fd,safe⟩ := guard x y (.inl hx) xy
        rw [ac _ fd]
        exact ⟨b.forced_sparse r fd,safe hx⟩
    · exact False.elim ((pl x hx).1 ⟨y,xy⟩)
  · intro c s x y hx xy hy
    have sd : ¬ b.Dense (b.own y) := fun h =>
      ((b.dense_info r h).2.1 y rfl).1 ⟨x,r.meet_sym xy⟩
    have gc := good c s
    have gd := good _ sd
    have ox : b.rk x = b.rank c := congrArg b.rank ((b.hit_own hx).trans gc.1)
    have ne := r.meet_diff xy
    by_cases lo : b.rk y < b.rank c
    · exact P.upper R hx xy hy lo gc gd r
    · exact P.upper R hy (r.meet_sym xy) hx
        (show b.rk x < b.rk y by omega) gd gc r

end Policy

variable (b)

theorem sparse_solution (r : b.Rules) : ∃ g, b.SparseSolution g := by
  obtain ⟨P⟩ := b.fixed r
  obtain ⟨R⟩ := b.requests r
  obtain ⟨g,h⟩ := P.stages R r 3
  exact ⟨g,P.sparse R r h⟩

/-- Pull the two outer neighbors back across the link matching. -/
theorem pullback (r : b.Rules) (u v : V) :
    Small (fun x => ∃ y, b.link x y ∧ (y = u ∨ y = v)) := by
  rintro x y z ⟨a,xa,ha⟩ ⟨d,yd,hd⟩ ⟨f,zf,hf⟩
  have h : a = d ∨ a = f ∨ d = f := by grind
  rcases h with h | h | h
  · subst d
    exact .inl (r.link_fun (r.link_sym xa) (r.link_sym yd))
  · subst f
    exact .inr (.inl (r.link_fun (r.link_sym xa) (r.link_sym zf)))
  · subst f
    exact .inr (.inr (r.link_fun (r.link_sym yd) (r.link_sym zf)))

theorem attach_dense (r : b.Rules) {g : C → V} (s : b.SparseSolution g) {c : C}
    (hd : b.Dense c) (work : ¬b.SetAside c) :
    ∃ e, b.own e = c ∧ ∀ x y, b.Hit e x → b.link x y →
      ¬b.Dense (b.own y) ∧ ¬b.Near (g (b.own y)) y := by
  obtain ⟨d,part,targ⟩ := (b.dense_info r hd).2.2
  have sd : ¬ b.Dense d := fun h => work ⟨hd,d,part,h⟩
  obtain ⟨e,oe,avoid⟩ := b.avoid_two r c _
    (b.pullback r (b.prev (g d)) (b.next (b.next (g d))))
    (fun _ h => .inl ⟨h.choose,h.choose_spec.1⟩)
  refine ⟨e,oe,?_⟩
  intro x y hx xy
  have ox := (b.hit_own hx).trans oe
  rw [targ x y ox xy]
  refine ⟨sd,?_⟩
  intro hnear
  rcases hnear with h | h
  · exact (s.link d sd _ _ h (r.link_sym xy)).1 (ox.symm ▸ hd)
  · exact avoid x hx ⟨y,xy,h⟩

structure Solution (f : C → V) : Prop where
  correct : ∀ c, ¬b.SetAside c → b.own (f c) = c ∧ b.Clear (f c)
  safe : ∀ c, ¬b.SetAside c → b.LinkSafe f (f c) ∧ b.CenterSafe f (f c)

theorem assemble (r : b.Rules) {g : C → V} (s : b.SparseSolution g) :
    ∃ f, b.Solution f ∧ ∀ c, ¬ b.Dense c → f c = g c := by
  have aux : ∀ c, ∃ e, (¬b.Dense c → e = g c) ∧
      (¬b.SetAside c → b.own e = c ∧ b.Clear e ∧ ∀ x y, b.Hit e x → b.link x y →
        ¬b.Dense (b.own y) ∧ ¬b.Near (g (b.own y)) y) := by
    intro c
    by_cases hd : b.Dense c
    · by_cases work : ¬b.SetAside c
      · obtain ⟨e,oe,link⟩ := b.attach_dense r s hd work
        exact ⟨e,fun h => False.elim (h hd),fun _ => ⟨oe,
          fun x hx => ((b.dense_info r hd).2.1 x ((b.hit_own hx).trans oe)).2,link⟩⟩
      · exact ⟨g c,fun _ => rfl,fun h => False.elim (work h)⟩
    · exact ⟨g c,fun _ => rfl,fun _ =>
        ⟨(s.correct c hd).1,(s.correct c hd).2,s.link c hd⟩⟩
  let f := fun c => Classical.choose (aux c)
  have spec := fun c => Classical.choose_spec (aux c)
  have same : ∀ c, ¬b.Dense c → f c = g c := fun c => (spec c).1
  refine ⟨f,⟨fun c w => ⟨((spec c).2 w).1,((spec c).2 w).2.1⟩,?_⟩,same⟩
  intro c wc
  obtain ⟨oe,_,safe⟩ := (spec c).2 wc
  constructor
  · intro x y hx xy
    obtain ⟨sy,h⟩ := safe _ _ hx xy
    rw [same _ sy]
    exact h
  · intro x y hx xy
    have sc : ¬b.Dense c := fun hd =>
      ((b.dense_info r hd).2.1 x ((b.hit_own hx).trans oe)).1 ⟨y,xy⟩
    have sy : ¬b.Dense (b.own y) := fun hd =>
      ((b.dense_info r hd).2.1 y rfl).1 ⟨x,r.meet_sym xy⟩
    rw [same c sc] at hx
    rw [same _ sy]
    exact s.center c sc x y hx xy

theorem select (r : b.Rules) :
    ∃ f : C → V, (∀ c, ¬b.SetAside c → b.own (f c) = c ∧ b.Clear (f c)) ∧
    ∀ c d, ¬b.SetAside c → ¬b.SetAside d → ¬ b.Conflict (f c) (f d) := by
  obtain ⟨g,s⟩ := b.sparse_solution r
  obtain ⟨f,sol,_⟩ := b.assemble r s
  refine ⟨f,sol.correct,?_⟩
  intro c d wc wd h
  rcases h with ⟨x,y,hx,xy,hy⟩ | ⟨x,y,hx,xy,hy⟩ | ⟨x,y,hx,xy,hy⟩
  · have no := (sol.safe c wc).1 _ _ hx xy
    rw [(b.near_own hy).trans (sol.correct d wd).1] at no
    exact no hy
  · have no := (sol.safe d wd).1 _ _ hx xy
    rw [(b.near_own hy).trans (sol.correct c wc).1] at no
    exact no hy
  · have no := (sol.safe c wc).2 _ _ hx xy
    rw [(b.hit_own hy).trans (sol.correct d wd).1] at no
    exact no hy

#print axioms select
end Selection.Board
