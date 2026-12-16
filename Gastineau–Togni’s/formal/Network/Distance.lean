import Network.Layout

/-! Check the whole-graph distance test on the assigned cycle edges. -/
namespace Network.Net

variable {V E C : Type} {G : Net V E} {S T : G.State C}
  {x y z : V} {e d : E}

theorem Adj.rev (h : G.Adj x y) : G.Adj y x := by
  obtain ⟨e,j⟩ := h
  exact ⟨e,j.rev⟩

theorem Close.rev (h : G.Close x y) : G.Close y x := by
  rcases h with eq | h | ⟨z,a,b⟩
  · exact .inl eq.symm
  · exact .inr (.inl h.rev)
  · exact .inr (.inr ⟨z,b.rev,a.rev⟩)

def SafeEdge (G : Net V E) (e : E) :=
  ∀ x, G.I x e → ¬G.Leaf x ∧ ¬G.Marked x

def Far (G : Net V E) (e d : E) := ∀ x, G.I x e → ∀ y, G.I y d → ¬G.Close x y

theorem Far.rev (h : G.Far e d) : G.Far d e := fun x ix y iy t => h y iy x ix t.rev

namespace Family
variable (A : Family S)

theorem neighbors (p : A.Slot) (h : G.Adj (A.node p) z) :
    z = A.node (A.prev p) ∨ z = A.node (A.next p) ∨ z = A.out p := by
  obtain ⟨e,j⟩ := h
  rcases ((A.ring p.1).star p.2).all _ j.left with rfl | rfl | rfl
  · exact .inl (((A.ring p.1).incoming p.2).unique j)
  · exact .inr (.inl ((A.join p).unique j))
  · exact .inr (.inr (((A.ring p.1).outer p.2).unique j))

theorem direct_edge {p q : A.Slot} (diff : p.1 ≠ q.1)
    (h : G.Adj (A.node p) (A.node q)) : A.out p = A.node q := by
  rcases A.neighbors p h with he | he | he
  · have own := congrArg Sigma.fst (A.node_inj he).symm
    exact False.elim (diff own)
  · have own := congrArg Sigma.fst (A.node_inj he).symm
    exact False.elim (diff own)
  · exact he.symm

variable {A}
namespace Long
variable (L : A.Long) {p q s t : A.Slot}

theorem hit (i : G.I x (A.arc s)) : ∃ p, L.layout.Hit s p ∧ A.node p = x := by
  rcases (A.join s).all i with he | he
  · exact ⟨s,L.layout.left _,he.symm⟩
  · exact ⟨A.next s,L.layout.right _,he.symm⟩

theorem safe (cl : L.layout.Clear s) : G.SafeEdge (A.arc s) := by
  intro x i
  obtain ⟨p,h,rfl⟩ := L.hit i
  refine ⟨(A.ring p.1).on_not_leaf (A.on_node p),?_⟩
  rintro ⟨z,hz,leaf⟩
  rcases A.neighbors p hz with rfl | rfl | rfl
  · exact (A.ring _).on_not_leaf (A.on_node (A.prev p)) leaf
  · exact (A.ring _).on_not_leaf (A.on_node (A.next p)) leaf
  · exact cl _ h leaf

theorem near (h : L.layout.Hit s p) :
    L.layout.Near s (A.prev p) ∧ L.layout.Near s (A.next p) := by
  change p = s ∨ p = A.next s at h
  rcases h with rfl | rfl
  · exact ⟨.inr (.inl rfl),.inl (.inr rfl)⟩
  · rw [A.pn]
    exact ⟨.inl (.inl rfl),.inr (.inr rfl)⟩

theorem neighbor_or_arm (h : L.layout.Hit s p) (i : G.Adj (A.node p) z) :
    (∃ u : A.Slot, u.1 = s.1 ∧ L.layout.Near s u ∧ A.node u = z) ∨ A.out p = z := by
  have op : p.1 = s.1 := L.layout.hit_own h
  rcases A.neighbors p i with he | he | he
  · exact .inl ⟨A.prev p,op,(L.near h).1,he.symm⟩
  · exact .inl ⟨A.next p,op,(L.near h).2,he.symm⟩
  · exact .inr he.symm

theorem conflict (diff : s.1 ≠ t.1) (hp : L.layout.Hit s p)
    (hq : L.layout.Hit t q) (h : G.Close (A.node p) (A.node q)) :
    L.layout.Conflict s t := by
  have op : p.1 = s.1 := L.layout.hit_own hp
  have oq : q.1 = t.1 := L.layout.hit_own hq
  have pq : p.1 ≠ q.1 := fun he => diff (op.symm.trans (he.trans oq))
  rcases h with eq | adj | ⟨z,a,b⟩
  · exact False.elim (pq (congrArg Sigma.fst (A.node_inj eq)))
  · exact .inl ⟨p,q,hp,⟨pq,A.direct_edge pq adj⟩,.inl hq⟩
  · rcases L.neighbor_or_arm hp a with ⟨u,ou,hu,rfl⟩ | arm
    · have qu : q.1 ≠ u.1 := fun he => diff (ou.symm.trans (he.symm.trans oq))
      exact .inr (.inl ⟨q,u,hq,⟨qu,A.direct_edge qu b.rev⟩,hu⟩)
    rcases L.neighbor_or_arm hq b.rev with ⟨u,ou,hu,rfl⟩ | arm'
    · have pu : p.1 ≠ u.1 := fun he => diff (op.symm.trans (he.trans ou))
      exact .inl ⟨p,u,hp,⟨pu,arm⟩,hu⟩
    · exact .inr (.inr ⟨p,q,hp,⟨fun he => pq (congrArg Sigma.fst (A.node_inj he)),
        arm.trans arm'.symm⟩,hq⟩)

theorem far (diff : s.1 ≠ t.1) (good : ¬ L.layout.Conflict s t) :
    G.Far (A.arc s) (A.arc t) := by
  intro x ix y iy
  obtain ⟨p,hp,rfl⟩ := L.hit ix
  obtain ⟨q,hq,rfl⟩ := L.hit iy
  exact fun h => good (L.conflict diff hp hq h)

end Long

/-- Simultaneously assign all the requested cycle arcs. -/
theorem place (A : Family S) (F : C → E) (tasks : C → Prop)
    (choice : ∀ k, tasks k → (A.ring k).Has (F k)) (L : List C) :
    ∃ T : G.State C, A.Prepared T ∧ ∀ k ∈ L, tasks k → T.hole k = F k := by
  induction L with
  | nil => exact ⟨S,A.initial,fun k h => False.elim (List.not_mem_nil h)⟩
  | cons k L ih =>
    obtain ⟨T,pt,done⟩ := ih
    by_cases h : tasks k
    · obtain ⟨i,eq⟩ := choice _ h
      obtain ⟨U,pu,placed,rest,_⟩ := pt.rotate k i
      refine ⟨U,pu,?_⟩
      intro l hl tl
      by_cases he : l = k
      · subst l
        exact placed.trans eq
      · exact (rest l he).trans (done l ((List.mem_cons.mp hl).resolve_left he) tl)
    · refine ⟨T,pt,?_⟩
      intro l hl tl
      rcases List.mem_cons.mp hl with rfl | mem
      · exact False.elim (h tl)
      · exact done _ mem tl

namespace Long
variable (L : A.Long)

/-- The graph-level conclusion prior to the isolated-pairs calculation. -/
theorem selected (high : A.High) (indices : List C) (cover : ∀ k, k ∈ indices) :
    ∃ T : G.State C, A.Prepared T ∧
      (∀ k, ¬L.layout.SetAside k → G.SafeEdge (T.hole k)) ∧
      ∀ k l, k ≠ l → ¬L.layout.SetAside k → ¬L.layout.SetAside l →
        G.Far (T.hole k) (T.hole l) := by
  obtain ⟨f,ok,good⟩ := L.layout.select (L.rules high)
  have own : ∀ k, ¬L.layout.SetAside k → (f k).1 = k := fun k h => (ok k h).1
  let F := fun k => A.arc (f k)
  have has : ∀ k, ¬L.layout.SetAside k → (A.ring k).Has (F k) := by
    intro k h
    have ha := A.has_arc (f k)
    rw [own k h] at ha
    exact ha
  obtain ⟨T,pt,done⟩ := A.place F _ has indices
  refine ⟨T,pt,?_,?_⟩
  · intro k work
    rw [done k (cover k) work]
    exact L.safe (ok k work).2
  · intro k l ne wk wl
    rw [done k (cover k) wk,done l (cover l) wl]
    exact L.far (by rw [own k wk,own l wl]; exact ne) (good k l wk wl)

/-- In the absence of dense pairs all graph-level requirements follow. -/
theorem no_dense_pairs (high : A.High) (indices : List C) (cover : ∀ k, k ∈ indices)
    (no : ∀ k, ¬L.layout.SetAside k) : ∃ T : G.State C, G.Packing T.f := by
  obtain ⟨T,_,safe,far⟩ := L.selected high indices cover
  refine ⟨T,T.proper,?_⟩
  intro e he x ix
  obtain ⟨k,rfl⟩ := T.covers _ he
  have hx := safe k (no k) x ix
  refine ⟨hx.1,hx.2,?_⟩
  intro d hd ne
  obtain ⟨l,rfl⟩ := T.covers _ hd
  exact far k l (fun h => ne (congrArg T.hole h)) (no k) (no l) x ix

#print axioms selected
#print axioms no_dense_pairs
end Long
end Family
end Network.Net
