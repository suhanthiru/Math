import Network.RootTie
import Network.GapEnd
import Selection.Marked

/-! The two outcomes of rank maximization with prescribed colors yield safe
choices at the root, or an impossible gap. -/
namespace Network.Net

def Away {V E : Type} (G : Net V E) (x y : V) := y ≠ x ∧ ¬G.Adj y x

namespace Family
open Hue Selection
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {H : Catalog C} {M : Catalog E} {x : V} {e : E} {p q : A.Slot}

namespace Long
variable (L : A.Long)

theorem six (u v y z : A.Slot) (adj : L.layout.Adj u v) (adj' : L.layout.Adj y z)
    (a : L.layout.meet u y) (b : L.layout.meet v z) : False := by
  obtain ⟨uv,s⟩ := L.adj adj
  obtain ⟨yz,t⟩ := L.adj adj'
  have f : (A.ring y.1).Arm (A.node y) (A.out u) := a.2.symm ▸ A.on_arm y
  have j : (A.ring z.1).Arm (A.node z) (A.out v) := b.2.symm ▸ A.on_arm z
  exact six_cycle s t (A.on_arm u) f (uv.symm ▸ A.on_arm v)
    (yz.symm ▸ j) (A.diff_cycle (A.on_arm u) f a.1)

theorem root_mark (pe : G.Pendant (A.node p) e)
    (low : A.hue p.1 = Z) (long : 5 ≤ (A.ring p.1).n) : L.layout.RootMark p := by
  obtain ⟨z,_,arm,leaf⟩ := pe.arm (A.on_node p)
  have m : L.layout.mark p := by change G.Leaf (A.out p); rw [(A.on_arm p).unique arm]; exact leaf
  refine ⟨m,congrArg rank low,?_,?_,L.six⟩
  · intro eq
    exact (A.ring p.1).nx3 long p.2 (eq_of_heq (Sigma.mk.inj eq).2)
  intro t u v a contact b
  obtain ⟨pt,xa⟩ := L.two a
  obtain ⟨uv,xb⟩ := L.two b
  have bad := (L.marked m).center_two xa (pt.symm ▸ A.on_arm t)
    (show (A.ring u.1).Arm (A.node u) (A.out t) from contact.2.symm ▸ A.on_arm u)
    contact.1 xb
  exact ⟨fun mv => bad.1 (uv.symm ▸ L.marked mv),
    fun ⟨w,l⟩ => bad.2 _ (uv.symm ▸ L.direct l)⟩

theorem marked_away (m : L.layout.RootMark p) (other : q ≠ p)
    (no : ¬L.layout.Adj p q) : G.Away (A.node p) (A.node q) := by
  refine ⟨fun eq => other (A.node_inj eq),?_⟩
  intro a
  rcases A.neighbors p a.rev with h|h|h
  · exact no (.inr (by rw [A.node_inj h]; exact A.np _))
  · exact no (.inl (A.node_inj h).symm)
  exact (A.on_arm q).not_leaf (h.symm ▸ m.mark)

theorem marked_case (hi : A.High) (pe : G.Pendant (A.node p) e)
    (low : A.hue p.1 = Z) (long : 5 ≤ (A.ring p.1).n) :
    (∀ (K : Duo L), ∀ y, K.area y → G.Away (A.node p) y) ∧
    ∃ f, L.layout.Solution f ∧ ∀ k, ¬L.layout.SetAside k →
      ∀ q, L.layout.Hit (f k) q → G.Away (A.node p) (A.node q) := by
  have m := L.root_mark pe low long
  constructor
  · rintro K _ ⟨q,h,rfl⟩
    have ne : p.1 ≠ q.1 := by
      intro eq
      have := K.hue h
      rw [←eq,low] at this
      contradiction
    exact L.marked_away m (fun eq => ne (congrArg Sigma.fst eq.symm))
      (fun eq => ne (L.adj eq).1)
  obtain ⟨f,sol,ok⟩ := m.solution (L.rules hi)
  refine ⟨f,sol,?_⟩
  intro k wk q hq
  apply L.marked_away m
  · rintro rfl
    exact (sol.correct _ wk).2 _ hq m.mark
  intro a
  have eq := L.layout.hit_own hq
  have own : L.layout.own p = k := (L.layout.adj_own a).trans (eq.trans (sol.correct _ wk).1)
  exact ok q (own.symm ▸ hq) a

theorem outside_case (hi : A.High) (mf : G.Minimum M S.f) (pe : G.Pendant x e)
    (off : A.Outside x)
    (near : ∀ k g y l, (A.ring k).Arm g x → (A.ring k).Side g y → ¬ A.Shared k y l) :
    (∀ (K : Duo L), ∀ y, K.area y → G.Away x y) ∧
    ∃ f, L.layout.Solution f ∧ ∀ k, ¬L.layout.SetAside k →
      ∀ q, L.layout.Hit (f k) q → G.Away x (A.node q) := by
  let ban := fun p : A.Slot => A.out p = x
  let b := L.layout.omitAt ban
  have arm : ∀ {p}, ban p → (A.ring p.1).Arm (A.node p) x :=
    fun {p} h => (show A.out p = x from h) ▸ A.on_arm p
  have o : b.Outside ban := by
    constructor
    · intro p bp
      change A.out p = x at bp
      refine ⟨?_,?_,fun ⟨_,u⟩ => u.2.1 bp⟩
      · rintro ⟨q,l⟩
        exact off _ ((l.2.symm.trans bp) ▸ A.on_node q)
      intro leaf
      have lx : G.Leaf x := bp ▸ (show G.Leaf (A.out p) from leaf)
      obtain ⟨z,j,l⟩ := pe.tip
      obtain ⟨d,k⟩ := (arm bp).adj
      have eq := lx _ _ k.right j.left
      subst d
      exact (A.on_arm p).not_leaf ((k.rev.unique j) ▸ l)
    · intro p q bp a
      obtain ⟨c,col⟩ := pe.ordinary S
      have r : A.Restricted x e c p.1 (A.node p) := ⟨pe,off,col,arm bp⟩
      obtain ⟨oq,s⟩ := L.adj a
      obtain ⟨nm,nl⟩ := r.plain s
      apply Board.omit_clean
      refine ⟨fun ⟨_,l⟩ => nl _ (oq.symm ▸ L.direct l),
        fun m => nm (oq.symm ▸ L.marked m),?_⟩
      exact fun ⟨_,l⟩ => near _ _ _ _ (arm bp) s (oq.symm ▸ L.shared l)
    intro p q bp bq eq
    apply Classical.byContradiction
    intro ne
    exact A.diff_type (arm bp) (arm bq) (fun eq => ne (A.node_inj eq)) (Hue.inj eq)
  have safe : ∀ p, ¬ban p → G.Away x (A.node p) := by
    intro p good
    refine ⟨fun eq => off _ (eq ▸ A.on_node p),?_⟩
    intro a
    rcases A.neighbors p a with eq|eq|eq
    · exact off _ (eq.symm ▸ A.on_node (A.prev p))
    · exact off _ (eq.symm ▸ A.on_node (A.next p))
    exact good eq.symm
  constructor
  · rintro K _ ⟨p,h,rfl⟩
    exact safe p (fun bp => o.sparse bp (K.dense h))
  rcases o.result (Board.omit_rules (L.rules hi) ban) L.square with ⟨f,sol,skip⟩|⟨g,d,bg,h,j,fi,no⟩
  · exact ⟨f,Board.restore_solution (L.rules hi) sol skip,fun k wk q hit => safe q (skip k wk q hit)⟩
  exact False.elim (L.no_gap hi mf pe off bg h j fi no)

theorem rooted_selection (hi : A.High) (mf : G.Minimum M S.f) (pe : G.Pendant x e)
    (big : ∀ k, (A.ring k).On x → 5 ≤ (A.ring k).n) (settled : A.Settled x) :
    (∀ (K : Duo L), ∀ y, K.area y → G.Away x y) ∧
    ∃ f, L.layout.Solution f ∧ ∀ k, ¬L.layout.SetAside k →
      ∀ q, L.layout.Hit (f k) q → G.Away x (A.node q) := by
  rcases settled with ⟨k,⟨i,rfl⟩,low⟩|⟨off,near⟩
  · exact L.marked_case (p := ⟨k,i⟩) hi pe low (big k ⟨i,rfl⟩)
  exact L.outside_case hi mf pe off near

#print axioms rooted_selection
end Long
end Family
end Network.Net
