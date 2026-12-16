import Selection.Jump

/-! Glue the replacement choices. Only a five-position partner and a
single restricted gap can still require the local coloring argument. -/
namespace Selection.Board
variable {V C : Type} {b : Board V C} {g x y e t : V} {c d : C} {ban : V → Prop}

theorem not_aside_link (r : b.Rules) (l : b.link x y)
    (a : ¬b.SetAside (b.own x)) : ¬b.SetAside (b.own y) := by
  rintro ⟨hd,d,⟨p,q,op,oq,pq⟩,de⟩
  obtain ⟨_,_,u,_,all⟩ := b.dense_info r hd
  have eq := (all _ _ rfl (r.link_sym l)).trans ((all _ _ op pq).symm.trans oq)
  exact a ⟨eq.symm ▸ de,_,⟨_,_,rfl,rfl,l⟩,hd⟩

theorem together (r : b.Rules) {f : C → V}
    (ok : ∀ c, ¬b.SetAside c → b.own (f c) = c ∧ b.Clear (f c))
    (safe : ∀ c d, ¬b.SetAside c → ¬b.SetAside d → ¬b.Conflict (f c) (f d)) :
    b.Solution f := by
  refine ⟨ok,?_⟩
  intro c hc
  constructor
  · intro x y hit link near
    have eq := (b.hit_own hit).trans (ok _ hc).1
    exact safe _ _ hc (not_aside_link r link (eq.symm ▸ hc)) (.inl ⟨_,_,hit,link,near⟩)
  intro x y hit meet hy
  have ns : ¬b.SetAside (b.own y) :=
    fun set => ((b.dense_info r set.1).2.1 _ rfl).1 ⟨_,r.meet_sym meet⟩
  exact safe _ _ hc ns (.inr (.inr ⟨_,_,hit,meet,hy⟩))

theorem Isolated.conflict (h : b.Isolated c d) (r : b.Rules) (oe : b.own e = c)
    (k : b.Conflict e t) : b.own t = d := by
  rcases k with ⟨x,y,hx,xy,hy⟩ | ⟨x,y,hx,xy,hy⟩ | ⟨x,y,hx,xy,_⟩
  · exact (b.near_own hy).symm.trans ((h _ ((b.hit_own hx).trans oe)).2 _ xy)
  · exact (b.hit_own hx).symm.trans ((h _ ((b.near_own hy).trans oe)).2 _ (r.link_sym xy))
  exact False.elim ((h _ ((b.hit_own hx).trans oe)).1.2 ⟨_,xy⟩)

theorem Isolated.clear (h : b.Isolated c d) (oe : b.own e = c) : b.Clear e :=
  fun _ hp => (h _ ((b.hit_own hp).trans oe)).1.1

namespace Gap
variable (h : b.Gap g d) (r : b.Rules) (o : b.Outside ban) (bg : ban g)
include h r o bg

theorem adjust {f : C → V} (sol : b.Solution f)
    (avoid : ∀ c, ¬b.SetAside c → c ≠ b.own g → b.Avoids ban (f c))
    {s t : V} (os : b.own s = b.own g) (ot : b.own t = d)
    (skip : ¬b.Hit s g) (safe : ¬b.Conflict s t)
    (other : t = f d ∨ b.Isolated d (b.own g)) : b.Resolved ban := by
  classical
  let c := b.own g
  have ne : c ≠ d := h.different r
  let F := fun i => if i = c then s else if i = d then t else f i
  have fs : F c = s := if_pos rfl
  have ft : F d = t := by simp [F,ne.symm]
  have fix : ∀ i, i ≠ c → i ≠ d → F i = f i := by
    intro i a v
    simp [F,a,v]
  have correct : ∀ i, ¬b.SetAside i → b.own (F i) = i ∧ b.Clear (F i) := by
    intro i wi
    by_cases a : i = c
    · rw [a,fs]
      exact ⟨os,(h.isolated r).clear os⟩
    by_cases v : i = d
    · subst i
      rw [ft]
      exact ⟨ot,other.elim (fun eq => eq.symm ▸ (sol.correct _ wi).2) (fun iso => iso.clear ot)⟩
    rw [fix i a v]
    exact sol.correct _ wi
  have change : ∀ i j, ¬b.SetAside j → b.Conflict (F i) (F j) → F i = f i := by
    intro i j wj k
    by_cases a : i = c
    · subst i
      rw [fs] at k
      have eq := (correct _ wj).1.symm.trans ((h.isolated r).conflict r os k)
      rw [eq,ft] at k
      exact False.elim (safe k)
    by_cases v : i = d
    · subst i
      rw [ft] at k ⊢
      rcases other with eq|iso
      · exact eq
      have eq := (correct _ wj).1.symm.trans (iso.conflict r ot k)
      rw [eq,fs] at k
      exact False.elim (safe (b.conflict_sym r k))
    exact fix i a v
  refine ⟨F,together r correct ?_,?_⟩
  · intro i j wi wj k
    apply sol.no_conflict wi wj
    rwa [←change i j wj k,←change j i wi (b.conflict_sym r k)]
  intro i wi
  by_cases a : i = c
  · rw [a,fs]
    exact o.alone bg os skip
  by_cases v : i = d
  · subst i
    rw [ft]
    obtain ⟨q,l,oq⟩ := h.plus
    intro p hit bp
    have op := (b.hit_own hit).trans ot
    have eq := o.unique bp bg
      ((congrArg b.rank (op.trans oq.symm)).trans ((r.link_top (r.link_sym l)).trans (h.top r).symm))
    exact ne ((congrArg b.own eq).symm.trans op)
  rw [fix i a v]
  exact avoid i wi a

theorem paired (iso : b.Isolated d (b.own g)) (ok : b.Compatible g d) :
    b.Resolved ban := by
  obtain ⟨s,t,os,ot,skip,safe⟩ := ok
  let rest := fun p => ban p ∧ p ≠ g
  have small : b.Outside rest :=
    ⟨fun h => o.clean h.1,fun h => o.next h.1,fun u v => o.unique u.1 v.1⟩
  obtain ⟨A⟩ := b.arrows r
  have fine : ∀ c, b.Forced c → b.Avoids rest (A.first c) := by
    intro c fc p hp bad
    have top := (congrArg b.rank ((b.hit_own hp).trans (A.early _ fc).own)).trans (b.forced_top r fc)
    exact bad.2 (o.unique bad.1 bg (top.trans (h.top r).symm))
  obtain ⟨f,sol,avoid⟩ := small.solve r A fine
  apply h.adjust r o bg sol _ os ot skip safe (.inr iso)
  intro c wc diff p hit bp
  have op := (b.hit_own hit).trans (sol.correct _ wc).1
  exact avoid _ wc _ hit ⟨bp,fun eq => diff (op.symm.trans (congrArg _ eq))⟩

end Gap

theorem Outside.result (o : b.Outside ban) (r : b.Rules) (sq : b.NoSquare) :
    b.Resolved ban ∨ ∃ g d, ban g ∧ b.Gap g d ∧ b.Isolated d (b.own g) ∧
      b.Five d ∧ ¬b.Compatible g d := by
  apply otherwise
  intro fail
  rcases o.reduce r with ok|⟨g,d,bg,h⟩
  · contradiction
  have iso : b.Isolated d (b.own g) := by
    by_cases de : b.Dense d
    · exact h.dense r de
    by_cases five : b.Five (b.own g) ∧ b.Five d
    · exact h.pentagon r sq five.1 five.2
    obtain ⟨f,sol,avoid,partner⟩ := h.interim r de (fun a b => five ⟨a,b⟩) o bg
    obtain ⟨t,ot,skip,safe⟩ := h.attach r _ partner
    exact False.elim (fail (h.adjust r o bg sol avoid ot (sol.correct d (b.not_aside de)).1
      skip safe (.inl rfl)))
  have stuck : ¬b.Compatible g d := fun ok => fail (h.paired r o bg iso ok)
  exact ⟨g,d,bg,h,iso,Classical.byContradiction (fun k => stuck (h.long_partner r k)),stuck⟩

end Selection.Board
