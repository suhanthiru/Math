import Selection.Orient
import Selection.Geometry

namespace Selection.Board
variable {V C : Type} (b : Board V C)

def HasMark (c : C) := ∃ x, b.own x = c ∧ b.mark x

def Multi (c : C) :=
  ∃ x y, b.own x = c ∧ b.own y = c ∧ b.Linked x ∧ b.Linked y ∧ x ≠ y

def Active (c : C) := ¬ b.Dense c ∧ ¬ b.HasMark c ∧ b.Multi c
def Forced (c : C) := (b.HasMark c ∧ b.rank c = 2) ∨ b.Active c
def Flexible (c : C) := b.rank c = 2 ∧ ¬ b.Dense c ∧ ¬ b.Forced c

theorem forced_top (r : b.Rules) {c : C} (h : b.Forced c) : b.rank c = 2 := by
  rcases h with ⟨_,top⟩ | ⟨_,_,p,_,hp,_,⟨q,l⟩,_⟩
  · exact top
  · exact hp ▸ r.link_top l

theorem forced_sparse (r : b.Rules) {c : C} (h : b.Forced c) : ¬ b.Dense c := by
  rcases h with ⟨⟨x,hx,m⟩,_⟩ | a
  · exact fun hd => (b.dense_info r hd).2.1 x hx |>.2 <| m
  · exact a.1

theorem flexible_info {c : C} (h : b.Flexible c) :
    ¬ b.HasMark c ∧ ¬ b.Multi c := by
  have m : ¬ b.HasMark c := fun mm => h.2.2 (.inl ⟨mm,h.1⟩)
  exact ⟨m,fun u => h.2.2 (.inr ⟨h.2.1,m,u⟩)⟩

noncomputable def base (c : C) : V := Classical.choose (b.point c)
@[simp] theorem base_own (c : C) : b.own (b.base c) = c := Classical.choose_spec (b.point c)

/-- Each member of S owns two distinct linked positions. Designate one
linked position per member so no physical link is designated twice. -/
theorem assign_links (r : b.Rules) (S : C → Prop) (hs : ∀ c, S c → b.Multi c) :
    ∃ L : C → V, (∀ c, S c → b.own (L c) = c ∧ b.Linked (L c)) ∧
      ∀ c d, S c → S d → ¬ b.link (L c) (L d) := by
  classical
  let I := {c : C // S c}
  have choices : ∀ i : I, ∃ f : Bool → V,
      (∀ t, b.own (f t) = i.val ∧ b.Linked (f t)) ∧ Function.Injective f := by
    intro i
    obtain ⟨x,y,hx,hy,lx,ly,ne⟩ := hs _ i.property
    refine ⟨fun t => if t then x else y,?_,?_⟩
    · intro t
      cases t
      · exact ⟨hy,ly⟩
      · exact ⟨hx,lx⟩
    · intro u v h
      cases u <;> cases v <;> simp_all
  let f := fun i : I => Classical.choose (choices i)
  have hf := fun i : I => Classical.choose_spec (choices i)
  let val := fun p : I × Bool => f p.1 p.2
  have ho : ∀ p, b.own (val p) = p.1.val := fun p => ((hf _).1 p.2).1
  have hval : Function.Injective val := by
    rintro ⟨i,t⟩ ⟨j,u⟩ he
    have hij : i = j := Subtype.ext (((ho _).symm.trans (congrArg b.own he)).trans (ho _))
    subst j
    exact congrArg (Prod.mk i) ((hf i).2 he)
  let a := fun p : I × Bool => (p.1,!p.2)
  let R := fun p q => b.link (val p) (val q)
  have ha : Swap a := by
    constructor
    · rintro ⟨i,t⟩
      simp [a]
    · rintro ⟨i,t⟩
      cases t <;> simp [a]
  obtain ⟨P,hp,hr⟩ := Orientation.partial_alternating ha R
    (fun h => r.link_sym h) (fun h h' => hval (r.link_fun h h'))
    (fun _ h => r.link_diff h rfl)
  let t := fun i : I => if P (i,true) then true else false
  have ht : ∀ i, P (i,t i) := by
    intro i
    unfold t
    split
    · assumption
    · exact (hp (i,true)).mpr (by assumption)
  refine ⟨fun c => if h : S c then f ⟨c,h⟩ (t ⟨c,h⟩) else b.base c,?_,?_⟩
  · intro c hc
    dsimp only
    rw [dif_pos hc]
    exact (hf ⟨c,hc⟩).1 _
  · intro c d hc hd
    dsimp only
    rw [dif_pos hc, dif_pos hd]
    intro h
    exact (hr _ _ h).mp (ht ⟨d,hd⟩) (ht ⟨c,hc⟩)

/-- First two positions beyond a mark or beyond a link to d.
A mark is denoted by a loop in the bookkeeping function. -/
structure First (c d : C) (e : V) : Prop where
  own : b.own e = c
  clean : b.Clean e
  free : ¬ b.Linked (b.next e) ∧ ¬ b.mark (b.next e)
  anchor : (b.mark (b.prev e) ∧ d = c) ∨ ∃ u, b.link (b.prev e) u ∧ b.own u = d

theorem First.plain {b : Board V C} {c d : C} {e : V} (h : b.First c d e) :
    b.Plain e := by
  rintro _ (rfl | rfl)
  · exact ⟨h.clean.1,h.clean.2.1⟩
  · exact h.free

theorem First.used {b : Board V C} {c d : C} {e x : V} (h : b.First c d e)
    (hx : b.Hit e x) (hsh : b.Shared x) : x = b.next e :=
  hx.elim (fun he => False.elim (h.clean.2.2 (he ▸ hsh))) id

/-- The same first two positions, allowing either direction from
the witnessing mark or link. -/
def Anchor (c d : C) (p : V) :=
  (b.mark p ∧ d = c) ∨ ∃ u, b.link p u ∧ b.own u = d

structure Facing (c d : C) (e : V) : Prop where
  own : b.own e = c
  plain : b.Plain e
  dir : (b.Clean e ∧ b.Anchor c d (b.prev e)) ∨
    (b.Clean (b.next e) ∧ b.Anchor c d (b.next (b.next e)))

open Classical in
noncomputable def focus (e : V) : V := if b.Clean e then b.next e else e
open Classical in
noncomputable def back (e : V) : V :=
  if b.Clean e then b.prev e else b.next (b.next e)

theorem focus_own (e : V) : b.own (b.focus e) = b.own e := by
  unfold focus
  split <;> simp

theorem back_own (e : V) : b.own (b.back e) = b.own e := by
  unfold back
  split <;> simp

theorem focus_two (e : V) : b.Two (b.focus e) (b.back e) := by
  unfold focus back Two
  split <;> simp

namespace Facing
variable {b} {c d : C} {e x : V}

theorem ofFirst (h : b.First c d e) : b.Facing c d e :=
  ⟨h.own,h.plain,.inl ⟨h.clean,h.anchor⟩⟩

theorem used (h : b.Facing c d e) (hx : b.Hit e x) (sh : b.Shared x) :
    x = b.focus e := by
  unfold focus
  split
  · rename_i he
    exact hx.resolve_left (fun eq => he.2.2 (eq ▸ sh))
  · rename_i he
    have clean := (h.dir.resolve_left (fun t => he t.1)).1
    exact hx.resolve_right (fun eq => clean.2.2 (eq ▸ sh))

theorem witness (h : b.Facing c d e) (act : ¬b.Silent e) :
    b.Anchor c d (b.back e) := by
  unfold back
  split
  · rename_i he
    rcases h.dir with ht | ht
    · exact ht.2
    apply False.elim
    apply act
    rintro _ (rfl | rfl)
    · exact he.2.2
    · exact ht.1.2.2
  · rename_i he
    exact (h.dir.resolve_left (fun t => he t.1)).2

theorem sole (h : b.Facing c d e) (r : b.Rules) (act : ¬b.Silent e)
    (near : b.Near e x) (link : b.Linked x) : x = b.back e := by
  have sh : b.Shared (b.focus e) :=
    Classical.byContradiction fun no => act (fun p hp s => no (h.used hp s ▸ s))
  rcases near with hit | t | t
  · exact False.elim ((h.plain x hit).1 link)
  · subst x
    unfold focus at sh
    unfold back
    split
    · rfl
    · rename_i bad
      rw [if_neg bad] at sh
      exact False.elim (r.link_adj (b.adj_prev _) link sh)
  · subst x
    unfold focus at sh
    unfold back
    split
    · rename_i good
      rw [if_pos good] at sh
      exact False.elim (r.link_adj (b.adj_sym (b.adj_next _)) link sh)
    · rfl

end Facing

/-- A backup link can be found on the target side avoiding the mate of any
specified link, whenever two distinct cycles choose each other. -/
def Backups (c d : C) := ∀ p u, b.own p = c → b.link p u → b.own u = d →
  ∃ v w, b.own v = d ∧ b.link v w ∧ b.own w = c ∧ v ≠ u

structure Arrows where
  aim : C → C
  first : C → V
  early : ∀ c, b.Forced c → b.Facing c (aim c) (first c)
  backup : ∀ c d, b.Forced c → b.Forced d → c ≠ d → aim c = d → aim d = c →
    b.Backups c d

theorem arrows (r : b.Rules) : Nonempty b.Arrows := by
  classical
  obtain ⟨L,hl,hno⟩ := b.assign_links r b.Active (fun _ h => h.2.2)
  have hU : ∀ c, ∃ u, b.Active c → b.link (L c) u := by
    intro c
    by_cases h : b.Active c
    · obtain ⟨u,hu⟩ := (hl c h).2
      exact ⟨u,fun _ => hu⟩
    · exact ⟨b.base c,fun a => False.elim (h a)⟩
  let U := fun c => Classical.choose (hU c)
  have hu : ∀ c, b.Active c → b.link (L c) (U c) :=
    fun c => Classical.choose_spec (hU c)
  let aim := fun c => if b.Active c then b.own (U c) else c
  have initial : ∀ c, ∃ e, b.Forced c → b.First c (aim c) e := by
    intro c
    by_cases m : b.HasMark c
    · obtain ⟨p,hp,hm⟩ := m
      have na : ¬b.Active c := fun a => a.2.1 ⟨p,hp,hm⟩
      exact ⟨_,fun _ => ⟨(b.onext p).trans hp,r.mark_adj (b.adj_next p) hm,
        r.mark_two (b.two_next p) hm,.inl ⟨by simpa using hm,by simp [aim,na]⟩⟩⟩
    by_cases a : b.Active c
    · have lo := (hl c a).1
      rcases b.link_gap_or_dense r (hu c a) with ⟨p,v,hp,hv,pv,n1,n2⟩ | bad
      · have o1 := (b.onext p).trans (hp.trans lo)
        have o2 := (b.onext _).trans o1
        refine ⟨b.next p,fun _ => ⟨o1,⟨n1,fun mm => m ⟨_,o1,mm⟩,
          r.link_adj (b.adj_next p) ⟨_,pv⟩⟩,⟨n2,fun mm => m ⟨_,o2,mm⟩⟩,
          .inr ⟨v,by simpa using pv,by simpa [aim,a] using hv⟩⟩⟩
      · exact False.elim (a.1 (lo ▸ bad.1))
    · exact ⟨b.base c,fun h => False.elim (h.elim (fun t => m t.1) a)⟩
  refine ⟨aim,fun c => Classical.choose (initial c),fun c h => Facing.ofFirst (Classical.choose_spec (initial c) h),?_⟩
  intro c d _ _ ne ac ad
  have ca : b.Active c := Classical.byContradiction fun h => ne (by simpa [aim,h] using ac)
  have da : b.Active d := Classical.byContradiction fun h => ne.symm (by simpa [aim,h] using ad)
  have oc : b.own (U c) = d := by simpa [aim,ca] using ac
  have od : b.own (U d) = c := by simpa [aim,da] using ad
  intro p u _ _ _
  by_cases k : U c = u
  · refine ⟨L d,U d,(hl d da).1,hu d da,od,?_⟩
    intro he
    exact hno c d ca da ((k.trans he.symm) ▸ hu c ca)
  · exact ⟨U c,L c,oc,r.link_sym (hu c ca),(hl c ca).1,k⟩

end Selection.Board
