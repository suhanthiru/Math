import Selection.Arrows

/-! Runs of consecutive positions meeting lower cycles. The alternatives
use the boundary of the run, unless it fills the entire cycle. -/
namespace Selection.Board

variable {V C : Type} (b : Board V C)

def DownPair (c : C) := ∃ x, b.own x = c ∧ b.Down x ∧ b.Down (b.next x)
def Defer (c : C) := ¬b.Dense c ∧ ¬b.Forced c ∧ b.DownPair c

def To (d : C) (p : V) := ∃ u, b.meet p u ∧ b.own u = d

/-- A request for u on the lower cycle can only come from c. -/
def Exclusive (c : C) (u : V) :=
  b.rk u < b.rank c ∧ b.To c u ∧ (∀ x, b.meet u x → b.own x = c) ∧
  ∃ x y, b.meet x u ∧ b.Adj x y ∧ b.Shared y

/-- Every endpoint is next to some member of a shared run. -/
def Supported (e : V) := ∀ p, b.Hit e p → ∃ t, b.Adj p t ∧ b.Shared t

/-- An edge uses at most this one shared center. -/
def One (c : C) (u : V) :=
  b.Exclusive c u ∧ ∃ e, b.own e = c ∧ b.Plain e ∧ b.Supported e ∧
    ∀ p q, b.Hit e p → b.meet p q → q = u

def Full (c d : C) :=
  b.rank d < b.rank c ∧ (∀ x, b.own x = c → b.Shared x) ∧
  ∀ x y, b.own x = c → b.meet x y → b.own y = d

theorem growing (r : b.Rules) {c d : C} (lo : b.rank d < b.rank c) {x y : V}
    (ox : b.own x = c) (ha : b.Adj x y) (tx : b.To d x) :
    ∀ z, b.meet y z → b.own z = d := by
  obtain ⟨u,xu,ou⟩ := tx
  intro z yz
  have h : b.rk u < b.rk x := by simpa [rk,ou,ox] using lo
  exact (r.adj_down ha xu yz h).symm.trans ou

theorem at_end (r : b.Rules) {c d : C} (lo : b.rank d < b.rank c)
    {x y z : V} (ox : b.own x = c) (ha : b.Adj x y) (hz : b.Adj x z)
    (tx : b.To d x) (sy : b.Shared y) (nz : ¬b.To d z) :
    ∃ u, b.meet x u ∧ b.own u = d ∧ b.One c u := by
  have ns : ¬b.Shared z := by
    intro sz
    obtain ⟨w,zw⟩ := sz
    exact nz ⟨w,zw,b.growing r lo ox hz tx w zw⟩
  obtain ⟨u,xu,ou⟩ := tx
  obtain ⟨v,yv⟩ := sy
  have bin := b.binary r ha xu yv
  have sx : b.Shared x := ⟨u,xu⟩
  have nzl : ¬b.Linked z := fun hz' => r.link_adj (b.adj_sym hz) hz' sx
  have nzm : ¬b.mark z := fun hz' => (r.mark_adj (b.adj_sym hz) hz').2.2 sx
  obtain ⟨e,ex,_,hits⟩ := b.adj_hits hz
  refine ⟨u,xu,ou,⟨by simpa [rk,ou] using lo,⟨x,r.meet_sym xu,ox⟩,
    (fun w hw => (congrArg _ (bin.2 w hw)).trans ox),x,y,xu,ha,⟨v,yv⟩⟩,
    e,(b.hit_own ex).symm.trans ox,?_,?_,?_⟩
  · intro p hp
    rcases hits _ hp with rfl | rfl
    · exact r.shared_free sx
    · exact ⟨nzl,nzm⟩
  · intro p hp
    rcases hits _ hp with rfl | rfl
    · exact ⟨_,ha,v,yv⟩
    · exact ⟨_,b.adj_sym hz,sx⟩
  · intro p q hp pq
    rcases hits _ hp with rfl | rfl
    · exact bin.1 q pq
    · exact False.elim (ns ⟨q,pq⟩)

theorem alternatives (r : b.Rules) {c : C} (pair : b.DownPair c) :
    (∃ d, b.Full c d) ∨ (∃ u v, b.own u = b.own v ∧ u ≠ v ∧ b.One c u ∧ b.One c v) := by
  obtain ⟨x,ox,⟨u,xu,lu⟩,⟨v,xv,_⟩⟩ := pair
  let d := b.own u
  have lo : b.rank d < b.rank c := by
    change b.rank d < b.rank (b.own x) at lu
    exact ox ▸ lu
  have tx : b.To d x := ⟨_,xu,rfl⟩
  have tn : b.To d (b.next x) := ⟨_,xv,(r.adj_down (b.adj_next _) xu xv lu).symm⟩
  by_cases h : ∀ y, b.own y = c → b.To d y
  · left
    refine ⟨d,lo,?_,?_⟩
    · intro z hz
      obtain ⟨w,zw,_⟩ := h z hz
      exact ⟨w,zw⟩
    · intro z w hz zw
      exact b.growing r lo ((b.oprev z).trans hz) (b.adj_prev z)
        (h _ ((b.oprev z).trans hz)) _ zw
  right
  have notall : ∃ y, b.own y = c ∧ ¬b.To d y := by
    apply Classical.byContradiction
    exact fun hn => h (fun y hy => Classical.byContradiction fun h' => hn ⟨y,hy,h'⟩)
  obtain ⟨y,oy,ny⟩ := notall
  let P := fun z => b.To d z ∧ b.To d (b.prev z)
  let Q := fun z => b.To d z ∧ b.To d (b.next z)
  have pn : P (b.next x) := ⟨tn,by simpa using tx⟩
  obtain ⟨i,oi,⟨ti,ti'⟩,ni⟩ := b.boundary P
    (((b.onext x).trans ox).trans oy.symm) pn (fun p => ny p.1)
  obtain ⟨j,oj,⟨tj,tj'⟩,nj⟩ := b.boundary_rev Q
    (ox.trans oy.symm) ⟨tx,tn⟩ (fun p => ny p.1)
  have noti : ¬b.To d (b.next i) := fun t => ni ⟨t,by simpa using ti⟩
  have notj : ¬b.To d (b.prev j) := fun t => nj ⟨t,by simpa using tj⟩
  have ne : i ≠ j := by
    intro he
    exact noti (he.symm ▸ tj')
  obtain ⟨a,ia,_⟩ := ti'
  obtain ⟨w,jw,_⟩ := tj'
  have ci := oi.trans ((b.onext x).trans ox)
  have cj := oj.trans ox
  obtain ⟨s,is',os,one⟩ := b.at_end r lo ci (b.adj_sym (b.adj_prev i)) (b.adj_next i)
    ti ⟨_,ia⟩ noti
  obtain ⟨t,jt,ot,two⟩ := b.at_end r lo cj (b.adj_next j) (b.adj_sym (b.adj_prev j))
    tj ⟨_,jw⟩ notj
  refine ⟨s,t,os.trans ot.symm,?_,one,two⟩
  intro hst
  subst t
  exact ne (b.meet_uniq r (r.meet_sym is') (r.meet_sym jt) (by simp [rk,ci,cj]))

/-- A request records a single unordered pair. No request means the upper
cycle can respond to every lower edge. -/
abbrev Request (V : Type) := Option (V × V)

def Ready (c : C) (g : C → V) (e : V) := b.own e = c ∧ b.Plain e ∧ b.Supported e ∧
  ∀ p q, b.Hit e p → b.meet p q → b.rk q < b.rank c ∧ ¬ b.Hit (g (b.own q)) q

structure Menu (c : C) (req : Request V) : Prop where
  info : ∀ u v, req = some (u,v) →
    b.own u = b.own v ∧ u ≠ v ∧ b.Exclusive c u ∧ b.Exclusive c v
  respond : ∀ g : C → V, (∀ u v, req = some (u,v) →
    ¬ (b.Hit (g (b.own u)) u ∧ b.Hit (g (b.own u)) v)) → ∃ e, b.Ready c g e

theorem menu_full (r : b.Rules) {c d : C} (full : b.Full c d) : b.Menu c none := by
  rcases full with ⟨lo,s,only⟩
  refine ⟨(fun _ _ h => nomatch h),?_⟩
  intro g _
  let bad := fun x => b.own x = c ∧ ∃ y, b.meet x y ∧ b.Hit (g d) y
  have small : Small bad := by
    rintro x y z ⟨ox,u,xu,hu⟩ ⟨oy,v,yv,hv⟩ ⟨oz,w,zw,hw⟩
    have hs := small_fiber (P := b.Hit (g d)) (x := g d) (y := b.next (g d)) (fun _ h => h)
    rcases hs u v w hu hv hw with h | h | h
    · subst v
      exact .inl (b.meet_uniq r (r.meet_sym xu) (r.meet_sym yv) (by simp [rk,ox,oy]))
    · subst w
      exact .inr (.inl (b.meet_uniq r (r.meet_sym xu) (r.meet_sym zw) (by simp [rk,ox,oz])))
    · subst w
      exact .inr (.inr (b.meet_uniq r (r.meet_sym yv) (r.meet_sym zw) (by simp [rk,oy,oz])))
  obtain ⟨e,oe,ok⟩ := b.avoid_two r c bad small
    (fun x h => .inr (s x h.1))
  have filled : b.Supported e := fun p hp =>
    ⟨_,b.adj_next p,s _ ((b.onext p).trans ((b.hit_own hp).trans oe))⟩
  refine ⟨e,oe,fun x h => r.shared_free (s x ((b.hit_own h).trans oe)),filled,?_⟩
  intro p q hp pq
  have op := (b.hit_own hp).trans oe
  have oq := only _ _ op pq
  refine ⟨by simpa [rk,oq] using lo,?_⟩
  rw [oq]
  exact fun h => ok _ hp ⟨op,q,pq,h⟩

theorem menu_one {c : C} {u : V} (h : b.One c u) {g : C → V}
    (ok : ¬ b.Hit (g (b.own u)) u) : ∃ e, b.Ready c g e := by
  obtain ⟨h,e,oe,plain,sup,only⟩ := h
  refine ⟨e,oe,plain,sup,?_⟩
  intro p q hp pq
  rw [only _ _ hp pq]
  exact ⟨h.1,ok⟩

theorem menu (r : b.Rules) {c : C} (pair : b.DownPair c) : ∃ req, b.Menu c req := by
  rcases b.alternatives r pair with ⟨d,h⟩ | ⟨u,v,ho,ne,one,two⟩
  · exact ⟨none,b.menu_full r h⟩
  refine ⟨some (u,v),?_,?_⟩
  · intro p q eq
    cases eq
    exact ⟨ho,ne,one.1,two.1⟩
  · intro g ok
    by_cases hit : b.Hit (g (b.own u)) u
    · exact b.menu_one two (g := g) (by rw [←ho]; exact fun h => ok u v rfl ⟨hit,h⟩)
    · exact b.menu_one one hit

end Selection.Board
