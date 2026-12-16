import Selection.Arrows

/-! Repair simultaneous requests on a mutual pair and record the properties
of the fixed choices that will be used on lower cycles. -/
namespace Selection.Board

variable {V C : Type} (b : Board V C)

def Clear (e : V) := ∀ p, b.Hit e p → ¬b.mark p

/-- A replacement edge can see links only to a fixed cycle, and no
link at one of its endpoints reaches that fixed edge or a neighbor. -/
def Guard (f : C → V) (e : V) := ∀ x y, b.Near e x → b.link x y →
  b.Forced (b.own y) ∧ (b.Hit e x → ¬ b.Near (f (b.own y)) y)

theorem near_hit {e x p : V} (hx : b.Near e x) (hp : b.Hit e p) :
    x = p ∨ b.Adj x p ∨ b.Two x p := by
  rcases hp with rfl | rfl <;> rcases hx with (rfl | rfl) | rfl | rfl <;>
    simp [Adj, Two]

theorem linked_hit (r : b.Rules) {e x : V} (hx : b.Hit e x) (hl : b.Linked x) :
    b.Clear e ∧ b.Silent e := by
  have aux : ∀ y, b.Hit e y → ¬ b.mark y ∧ ¬ b.Shared y := by
    intro y hy
    by_cases he : x = y
    · subst y
      exact ⟨fun m => r.mark_free m hl,fun s => (r.shared_free s).1 hl⟩
    · have ha := b.two_hit hx hy he
      exact ⟨fun m => (r.mark_adj (b.adj_sym ha) m).1 hl,r.link_adj ha hl⟩
  exact ⟨fun y h => (aux y h).1,fun y h => (aux y h).2⟩

theorem near_target (r : b.Rules) {e x y p q : V} (hx : b.Near e x)
    (hp : b.Hit e p) (xy : b.link x y) (pq : b.link p q) : b.own y = b.own q := by
  rcases b.near_hit hx hp with h | h
  · subst x
    exact congrArg _ (r.link_fun xy pq)
  · exact r.target h xy pq

theorem incident_avoid {x y : V} (ne : x ≠ y) : ∃ e, b.Hit e x ∧ ¬ b.Hit e y := by
  by_cases h : y = b.next x
  · exact ⟨b.prev x,.inr (b.np x).symm,fun hy => hy.elim
      (fun hh => b.gap (hh.symm.trans h)) (fun hh => ne (hh.trans (b.np x)).symm)⟩
  · exact ⟨x,b.left _,fun hy => hy.elim ne.symm h⟩

structure Policy where
  f : C → V
  a : C → C
  own : ∀ c, b.Forced c → b.own (f c) = c
  clear : ∀ c, b.Forced c → b.Clear (f c)
  safe : ∀ c, b.Forced c → b.Plain (f c) ∨ b.Guard f (f c)
  witness : ∀ c, b.Forced c → ¬ b.Silent (f c) → b.Facing c (a c) (f c)
  separate : ∀ c d, b.Forced c → b.Forced d → ¬ b.Silent (f c) →
    ¬ b.Silent (f d) → c ≠ d → a c = d → a d ≠ c

namespace Arrows

variable {b} (A : b.Arrows)

def adjust (c : C) := b.Forced c ∧ b.Forced (A.aim c) ∧
  A.aim c ≠ c ∧ A.aim (A.aim c) = c ∧ ¬ b.Silent (A.first c) ∧
  ¬ b.Silent (A.first (A.aim c)) ∧ pick c (A.aim c) = A.aim c

theorem skip_mate {c : C} (h : A.adjust c) : ¬ A.adjust (A.aim c) := by
  intro g
  obtain ⟨_,_,ne,eq,_,_,p⟩ := h
  have q := g.2.2.2.2.2.2
  rw [eq,pick_symm,p] at q
  exact ne q

/-- Build the replacement before defining the final policy. The unique
possible target is the other member of the mutual pair. -/
theorem replacement (r : b.Rules) {c : C} (h : A.adjust c) :
    ∃ e, b.own e = c ∧ b.Clear e ∧ b.Silent e ∧
      (∃ p, b.Hit e p ∧ b.Linked p) ∧
      ∀ x y, b.Near e x → b.link x y →
        b.own y = A.aim c ∧ (b.Hit e x → ¬ b.Near (A.first (A.aim c)) y) := by
  let d := A.aim c
  obtain ⟨fc,fd,ne,dc,_,s,_⟩ := h
  have fst := A.early d fd
  let t := A.first d
  have mate : ∃ u, b.link (b.back t) u ∧ b.own u = c := by
    rcases fst.witness s with ⟨_,bad⟩ | ⟨u,pu,hu⟩
    · exact False.elim (ne (bad.symm.trans dc))
    · exact ⟨u,pu,hu.trans dc⟩
  obtain ⟨u,pu,ou⟩ := mate
  obtain ⟨v,w,ov,vw,ow,vu⟩ := A.backup d c fd fc ne dc rfl
    _ _ ((b.back_own t).trans fst.own) pu ou
  obtain ⟨e,ev,eu⟩ := b.incident_avoid vu
  have good := b.linked_hit r ev ⟨_,vw⟩
  refine ⟨e,(b.hit_own ev).symm.trans ov,good.1,good.2,⟨v,ev,w,vw⟩,?_⟩
  intro x y hx xy
  refine ⟨(b.near_target r hx ev xy vw).trans ow,?_⟩
  intro ex ny
  have hy := fst.sole r s ny ⟨x,r.link_sym xy⟩
  have eq := r.link_fun (r.link_sym xy) (hy.symm ▸ pu : b.link y u)
  exact eu (eq ▸ ex)

include A in
theorem policy_choice (r : b.Rules) : ∃ P : b.Policy,
    P.a = A.aim ∧ ∀ c, P.f c = A.first c ∨
      (A.adjust c ∧ (∃ p, b.Hit (P.f c) p ∧ b.Linked p) ∧
        ∀ x y, b.Near (P.f c) x → b.link x y → b.own y = A.aim c) := by
  classical
  have core : ∀ c, ∃ e, (¬ A.adjust c → e = A.first c) ∧
      (A.adjust c → b.own e = c ∧ b.Clear e ∧ b.Silent e ∧
        (∃ p, b.Hit e p ∧ b.Linked p) ∧
        ∀ x y, b.Near e x → b.link x y →
          b.own y = A.aim c ∧ (b.Hit e x → ¬ b.Near (A.first (A.aim c)) y)) := by
    intro c
    by_cases h : A.adjust c
    · obtain ⟨e,he⟩ := A.replacement r h
      exact ⟨e,fun hh => False.elim (hh h),fun _ => he⟩
    · exact ⟨A.first c,fun _ => rfl,fun hh => False.elim (h hh)⟩
  let f := fun c => Classical.choose (core c)
  have hf := fun c => Classical.choose_spec (core c)
  have same : ∀ c, ¬b.Silent (f c) → ¬A.adjust c ∧ f c = A.first c := by
    intro c hn
    have no : ¬A.adjust c := fun h => hn ((hf c).2 h).2.2.1
    exact ⟨no,(hf c).1 no⟩
  have choice : ∀ c, f c = A.first c ∨
      (A.adjust c ∧ (∃ p, b.Hit (f c) p ∧ b.Linked p) ∧
        ∀ x y, b.Near (f c) x → b.link x y → b.own y = A.aim c) := by
    intro c
    by_cases h : A.adjust c
    · obtain ⟨_,_,_,use,guard⟩ := (hf c).2 h
      exact .inr ⟨h,use,fun x y hx xy => (guard x y hx xy).1⟩
    exact .inl ((hf c).1 h)
  refine ⟨⟨f,A.aim,?_,?_,?_,?_,?_⟩,rfl,choice⟩
  · intro c fc
    by_cases h : A.adjust c
    · exact ((hf c).2 h).1
    · exact (congrArg b.own ((hf c).1 h)).trans (A.early c fc).own
  · intro c fc
    by_cases h : A.adjust c
    · exact ((hf c).2 h).2.1
    · have eq : f c = A.first c := (hf c).1 h
      rw [eq]
      exact fun _ h => ((A.early c fc).plain _ h).2
  · intro c fc
    by_cases h : A.adjust c
    · right
      intro x y hx xy
      obtain ⟨ho,safe⟩ := ((hf c).2 h).2.2.2.2 x y hx xy
      have eq : f (A.aim c) = A.first (A.aim c) := (hf _).1 (A.skip_mate h)
      rw [ho,eq]
      exact ⟨h.2.1,safe⟩
    · left
      have eq : f c = A.first c := (hf c).1 h
      rw [eq]
      exact A.early c fc |>.plain
  · intro c fc hn
    rw [(same c hn).2]
    exact A.early c fc
  · intro c d fc fd hc hd ne ac ad
    obtain ⟨nc,ec⟩ := same c hc
    obtain ⟨nd,ed⟩ := same d hd
    rw [ec] at hc
    rw [ed] at hd
    rcases pick_cases c d with h | h
    · apply nd
      unfold adjust
      rw [ad, pick_symm]
      exact ⟨fd,fc,ne,ac,hd,hc,h⟩
    · apply nc
      unfold adjust
      rw [ac]
      exact ⟨fc,fd,ne.symm,ad,hc,hd,h⟩

include A in
theorem policy (r : b.Rules) : Nonempty b.Policy := by
  obtain ⟨P,_⟩ := A.policy_choice r
  exact ⟨P⟩

end Arrows

theorem fixed (r : b.Rules) : Nonempty b.Policy := by
  obtain ⟨A⟩ := b.arrows r
  exact A.policy r

end Selection.Board
