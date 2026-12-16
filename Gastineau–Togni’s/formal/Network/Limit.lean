import Network.Free

/-! At most twelve arcs of a partner are blocked by one arc. -/
namespace Network.Net.Family

variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {p q s t : A.Slot}

namespace Long
variable (L : A.Long)

noncomputable def mate (s : A.Slot) : A.Slot := by
  classical exact if h : L.layout.Linked s then Classical.choose h else s

theorem mate_eq (h : L.layout.link p q) : L.mate p = q := by
  have hp : L.layout.Linked p := ⟨q,h⟩
  have he : L.mate p = Classical.choose hp := by
    unfold mate
    exact dif_pos hp
  rw [he]
  exact A.node_inj ((Classical.choose_spec hp).2.symm.trans h.2)

def around (A : Family S) (p : A.Slot) :=
  [p,A.prev p,A.next p,A.prev (A.prev p)]
def touching (A : Family S) (p : A.Slot) := [p,A.prev p]

theorem around_mem (h : L.layout.Near s p) : s ∈ around A p := by
  change (p = s ∨ p = A.next s) ∨ p = A.prev s ∨ p = A.next (A.next s) at h
  rcases h with (rfl|rfl)|rfl|rfl <;> simp [around]

theorem touching_mem (h : L.layout.Hit s p) : s ∈ touching A p := by
  change p = s ∨ p = A.next s at h
  rcases h with rfl|rfl <;> simp [touching]

noncomputable def list12 (s : A.Slot) :=
  (around A (L.mate s) ++ around A (L.mate (A.next s))) ++
  (touching A (L.mate (A.prev s)) ++ touching A (L.mate (A.next (A.next s))))

theorem center_mem (h : L.layout.Hit s p) (link : L.layout.link p q)
    (adj : L.layout.Near t q) : t ∈ L.list12 s := by
  have ht : t ∈ around A (L.mate p) := by rw [L.mate_eq link]; exact L.around_mem adj
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  rcases h with rfl|rfl
  · exact .inl ht
  · exact .inr ht

theorem outer_mem (h : L.layout.Near s p) (link : L.layout.link p q)
    (adj : L.layout.Hit t q) : t ∈ L.list12 s := by
  have ht : t ∈ touching A (L.mate p) := by rw [L.mate_eq link]; exact L.touching_mem adj
  rcases h with i|i|i
  · exact L.center_mem i link (.inl adj)
  · subst p; exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl ht)))
  · subst p; exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr ht)))

end Long
namespace Duo
variable (K : Duo L)

theorem blocked (h : ¬K.Free) (hs : s.1 = K.a) (ht : t.1 = K.b) : L.layout.Conflict s t :=
  Classical.byContradiction fun no => h ⟨_,_,hs,ht,no⟩

theorem limit (h : ¬K.Free) : (A.ring K.b).n ≤ 12 := by
  let s : A.Slot := ⟨K.a,(A.ring K.a).first⟩
  let R := A.ring K.b
  let f := fun i : R.Pos => (⟨K.b,i⟩ : A.Slot)
  have inj : Function.Injective f := fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2
  let l := (Catalog.fin R.n).all.map f
  have nd : l.Nodup :=
    List.Pairwise.map f (fun _ _ h eq => h (inj eq)) (Catalog.fin R.n).nodup
  have sub : l ⊆ L.list12 s := by
    intro t m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rcases K.blocked (s := s) (t := f i) h rfl rfl with
      ⟨p,q,hp,pq,hq⟩ | ⟨p,q,hp,pq,hq⟩ | ⟨p,q,hp,pq,hq⟩
    · exact L.center_mem hp pq hq
    · exact L.outer_mem hq (L.link_rev pq) hp
    · have he : p.1 = K.a := L.layout.hit_own hp
      exact False.elim ((K.quiet (p := p) (.inl he)).1 ⟨_,pq⟩)
  have len : l.length = (A.ring K.b).n := by simp [l,Catalog.fin,R]
  rw [←len]
  exact (Lists.size nd sub).1

theorem size (h : ¬K.Free) (order : (A.ring K.a).n ≤ (A.ring K.b).n) :
    ((A.ring K.a).n,(A.ring K.b).n) ∈ Packing.Dense.sizes := by
  have ha := K.long_left
  obtain ⟨u,hu⟩ := (A.ring K.a).odd
  obtain ⟨v,hv⟩ := (A.ring K.b).odd
  have hb := K.limit h
  simp only [Packing.Dense.sizes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  omega

end Duo
end Network.Net.Family
