import Selection.Restrictions

/-!
Choose all sparse edges. The induction chooses edges in increasing rank.
The forbidden-position argument is uniform, also for top cycles with at
most one link. A triple center poses no exception.
-/
namespace Selection.Board

variable {V C : Type} {b : Board V C}

namespace Policy
variable (P : b.Policy) (R : b.Requests)

def Bad (x : V) := b.Linked x ∨ b.Down x ∨ P.Block x

theorem bad_shared {x : V} (h : P.Bad x) : b.Linked x ∨ b.Shared x := by
  rcases h with h | ⟨y,h,_⟩ | ⟨_,_,y,_,h⟩
  · exact .inl h
  · exact .inr ⟨y,h⟩
  · exact .inr ⟨y,h⟩

theorem adj_block (r : b.Rules) {x y u : V} (ha : b.Adj x y)
    (bad : P.Bad x) (yu : b.meet y u) (h : b.rk y < b.rk u) : P.Block x := by
  have hf := b.separated_types r (b.adj_sym ha) yu h
  exact (bad.resolve_left hf.2).resolve_left hf.1

theorem bad_independent (r : b.Rules) {c : C} (s : ¬ b.Dense c) (nf : ¬ b.Forced c)
    (nd : ¬ b.Defer c) : b.Independent c P.Bad := by
  intro x y ox ha bx by'
  have oy := (b.adj_own ha).symm.trans ox
  have multi : ¬b.Multi c := by
    intro h
    have copy := h
    obtain ⟨u,v,hu,_,⟨j,t⟩,_⟩ := copy
    have nm : ¬b.HasMark c := fun m => nf (.inl ⟨m,hu ▸ r.link_top t⟩)
    exact nf (.inr ⟨s,nm,h⟩)
  have dn : ¬b.DownPair c := fun h => nd ⟨s,nf,h⟩
  by_cases lx : b.Linked x
  · have ly := (P.bad_shared by').resolve_right (r.link_adj ha lx)
    exact multi ⟨x,y,ox,oy,lx,ly,b.adj_diff ha⟩
  by_cases ly : b.Linked y
  · exact r.link_adj (b.adj_sym ha) ly ((P.bad_shared bx).resolve_left lx)
  by_cases bl : P.Block x
  · obtain ⟨u,xu,hi⟩ := P.up r bl
    exact P.independent r ha bl (P.adj_block r (b.adj_sym ha) by' xu hi)
  by_cases br : P.Block y
  · obtain ⟨v,yv,hi⟩ := P.up r br
    exact P.independent r ha (P.adj_block r ha bx yv hi) br
  have dx := (bx.resolve_left lx).resolve_right bl
  have dy := (by'.resolve_left ly).resolve_right br
  rcases ha with h | h
  · exact dn ⟨x,ox,dx,h.symm ▸ dy⟩
  · exact dn ⟨y,oy,dy,h.symm ▸ dx⟩

/-- Marks of lower ranks are additional blocked positions. Their two
neighbors are clean, so they neither break independence nor flank a ban. -/
def Avoid (x : V) := P.Bad x ∨ b.mark x

theorem clean_not_avoid {x : V} (h : b.Clean x) : ¬ P.Avoid x := by
  rintro (bad | m)
  · exact (P.bad_shared bad).elim h.1 h.2.2
  · exact h.2.1 m

theorem avoid_adj (r : b.Rules) {x y u : V} (ha : b.Adj x y)
    (bad : P.Avoid x) (yu : b.meet y u) (h : b.rk y < b.rk u) : P.Block x :=
  P.adj_block r ha (bad.resolve_right (fun mk => (r.mark_adj ha mk).2.2 ⟨u,yu⟩)) yu h

theorem available (r : b.Rules) {c : C} (s : ¬ b.Dense c) (nf : ¬ b.Forced c)
    (nd : ¬ b.Defer c) :
    ∃ e, b.own e = c ∧ (∀ x, b.Hit e x → ¬ P.Avoid x) ∧ ¬R.Ban e := by
  have ind : b.Independent c P.Avoid := by
    intro x y hx ha ax ay'
    by_cases m : b.mark x
    · exact P.clean_not_avoid (r.mark_adj ha m) ay'
    by_cases n : b.mark y
    · exact P.clean_not_avoid (r.mark_adj (b.adj_sym ha) n) ax
    exact P.bad_independent r s nf nd hx ha (ax.resolve_right m) (ay'.resolve_right n)
  apply b.free_edge c P.Avoid R.Ban ind (fun _ _ => R.matching)
  intro e _ ban hl hr
  obtain ⟨_,_,a,b',_⟩ := R.ends ban
  obtain ⟨u,eu,hu⟩ := b.upward a
  obtain ⟨v,ev,hv⟩ := b.upward b'
  exact P.flank r R ban (P.avoid_adj r (b.adj_prev _) hl eu hu)
    (P.avoid_adj r (b.adj_sym (b.adj_next _)) hr ev hv)

/-- Against lower choices g, e is admissible on c. -/
def Good (g : C → V) (c : C) (e : V) :=
  b.own e = c ∧ b.Clear e ∧ ¬R.Ban e ∧
    ((b.Forced c ∧ e = P.f c) ∨
      (¬b.Forced c ∧ b.Plain e ∧ ∀ x y, b.Hit e x → b.meet x y →
        ¬ P.Block x ∧ (b.rk y < b.rank c → ¬ b.Hit (g (b.own y)) y)))

/-- An additional requirement can be imposed independently on the
fixed choices, on responses and on the choices without a shared run. -/
structure Limits (Q : V → Prop) : Prop where
  fixed : ∀ c, b.Forced c → Q (P.f c)
  supported : ∀ e, b.Defer (b.own e) → b.Supported e → Q e
  other : ∀ c, ¬ b.Dense c → ¬ b.Forced c → ¬ b.Defer c →
    ∃ e, b.own e = c ∧ (∀ x, b.Hit e x → ¬ P.Avoid x) ∧ ¬R.Ban e ∧ Q e

theorem choose (r : b.Rules) {Q : V → Prop} (safe : P.Limits R Q)
    (g : C → V) {c : C} (s : ¬ b.Dense c)
    (lower : ∀ d, b.rank d < b.rank c → ¬ R.Ban (g d)) : ∃ e, P.Good R g c e ∧ Q e := by
  by_cases fc : b.Forced c
  · refine ⟨P.f c,⟨P.own _ fc,P.clear _ fc,R.no_ban ?_,.inl ⟨fc,rfl⟩⟩,safe.fixed _ fc⟩
    intro x y hx _ h
    have top : b.rk x = 2 := by simp [rk,b.hit_own hx,P.own c fc,b.forced_top r fc]
    have bound : b.rk y ≤ 2 := b.bound _
    omega
  by_cases de : b.Defer c
  · have allowed : ∀ u v, R.req c = some (u,v) →
        ¬ (b.Hit (g (b.own u)) u ∧ b.Hit (g (b.own u)) v) := by
      intro u v h both
      exact lower _ (R.info h).2.2.2.1.1 ⟨c,u,v,h,both⟩
    obtain ⟨e,oe,pl,sup,lo⟩ := (R.definedAt c de).respond g allowed
    refine ⟨e,⟨oe,fun _ h => (pl _ h).2,R.no_ban ?_,.inr ⟨fc,pl,?_⟩⟩,safe.supported e (oe.symm ▸ de) sup⟩
    · intro x y hx xy hi
      have h1 := (lo _ _ hx xy).1
      have h2 : b.rk x = b.rank c := congrArg b.rank ((b.hit_own hx).trans oe)
      omega
    · intro x y hx xy
      refine ⟨?_,fun _ => (lo _ _ hx xy).2⟩
      intro block
      obtain ⟨u,xu,hi⟩ := P.up r block
      have h1 : b.rk x = b.rank c := congrArg b.rank ((b.hit_own hx).trans oe)
      have h2 := (lo _ _ hx xu).1
      omega
  · obtain ⟨e,oe,free,nb,safeE⟩ := safe.other _ s fc de
    have cl : b.Clear e := fun x h m => free x h (.inr m)
    refine ⟨e,⟨oe,cl,nb,.inr ⟨fc,fun x h => ⟨fun l => free x h (.inl (.inl l)),cl x h⟩,?_⟩⟩,safeE⟩
    intro x y hx xy
    refine ⟨fun h => free _ hx (.inl (.inr (.inr h))),?_⟩
    intro h
    have h1 : b.rk x = b.rank c := congrArg b.rank ((b.hit_own hx).trans oe)
    exact False.elim (free _ hx (.inl (.inr (.inl ⟨y,xy,h1.symm ▸ h⟩))))

theorem extend {g f : C → V} {c : C} {e : V} (good : P.Good R g c e)
    (eq : ∀ d, b.rank d < b.rank c → f d = g d) : P.Good R f c e := by
  obtain ⟨oe,cl,nb,h⟩ := good
  refine ⟨oe,cl,nb,?_⟩
  rcases h with a | ⟨nf,pl,u⟩
  · exact .inl a
  · right
    refine ⟨nf,pl,?_⟩
    intro x y hx xy
    refine ⟨(u _ _ hx xy).1,?_⟩
    intro lo
    rw [eq _ lo]
    exact (u _ _ hx xy).2 lo

def Through (n : Nat) (g : C → V) := ∀ c, b.rank c < n → ¬b.Dense c → P.Good R g c (g c)

theorem stages_with (r : b.Rules) {Q : V → Prop} (safe : P.Limits R Q) (n : Nat) :
    ∃ g, ∀ c, b.rank c < n → ¬b.Dense c → P.Good R g c (g c) ∧ Q (g c) := by
  classical
  induction n with
  | zero =>
    exact ⟨b.base,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨g,ok⟩ := ih
    have supply : ∀ c, ∃ e, (b.rank c < n → e = g c) ∧
        (b.rank c < n+1 → ¬b.Dense c → P.Good R g c e ∧ Q e) := by
      intro c
      by_cases h : b.rank c < n
      · exact ⟨g c,fun _ => rfl,fun _ => ok c h⟩
      by_cases ready : b.rank c < n+1 ∧ ¬b.Dense c
      · have low : ∀ d, b.rank d < b.rank c → ¬R.Ban (g d) := by
          intro d lt
          have dn := ready.1
          have ub := b.bound c
          have sd : ¬b.Dense d := fun hd =>
            (Nat.ne_of_lt (Nat.lt_of_lt_of_le lt ub)) (b.dense_info r hd).1
          exact (ok _ (by omega) sd).1.2.2.1
        obtain ⟨e,he⟩ := P.choose R r safe g ready.2 low
        exact ⟨e,fun h' => False.elim (h h'),fun _ _ => he⟩
      · exact ⟨g c,fun _ => rfl,fun hc sc => False.elim (ready ⟨hc,sc⟩)⟩
    let f := fun c => Classical.choose (supply c)
    have spec := fun c => Classical.choose_spec (supply c)
    refine ⟨f,?_⟩
    intro c hc sc
    obtain ⟨hc',safeE⟩ := (spec c).2 hc sc
    exact ⟨P.extend R hc' (fun d lt => (spec d).1 (by omega)),safeE⟩

theorem stages (r : b.Rules) (n : Nat) : ∃ g, P.Through R n g := by
  have safe : P.Limits R (fun _ => True) := by
    refine ⟨fun _ _ => trivial,fun _ _ _ => trivial,?_⟩
    intro c s nf nd
    obtain ⟨e,oe,av,nb⟩ := P.available R r s nf nd
    exact ⟨e,oe,av,nb,trivial⟩
  obtain ⟨g,ok⟩ := P.stages_with R r safe n
  exact ⟨g,fun c hc sc => (ok c hc sc).1⟩

end Policy
end Selection.Board
