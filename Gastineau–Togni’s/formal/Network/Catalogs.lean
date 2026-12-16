import Network.Finite

/-! Finite catalogs for the padding construction. -/
namespace Network

theorem Lists.map_inj {α β : Type} {f : α → β} {l : List α}
    (h : Function.Injective f) (nd : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun _ _ ne eq => ne (h eq)) nd

namespace Catalog
variable {α β : Type} (A : Catalog α) (B : Catalog β)

def sum : Catalog (α ⊕ β) where
  all := A.all.map Sum.inl ++ B.all.map Sum.inr
  nodup := by
    refine List.nodup_append.mpr ⟨Lists.map_inj (fun _ _ => Sum.inl.inj) A.nodup,
      Lists.map_inj (fun _ _ => Sum.inr.inj) B.nodup,?_⟩
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    intro eq
    contradiction
  mem := by
    intro u
    cases u <;> simp [A.mem,B.mem]

def product : Catalog (α × β) where
  all := A.all.flatMap fun a => B.all.map (Prod.mk a)
  nodup := by
    refine List.pairwise_flatMap.mpr ⟨fun a _ =>
      Lists.map_inj (fun _ _ h => (Prod.mk.inj h).2) B.nodup, ?_⟩
    apply List.Pairwise.imp _ A.nodup
    intro a b ne u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact fun eq => ne (Prod.mk.inj eq).1
  mem := by
    rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a,A.mem _,List.mem_map.mpr ⟨b,B.mem _,rfl⟩⟩

theorem cost_sum (f : Paint (α ⊕ β)) :
    (A.sum B).cost f = A.cost (fun e => f (.inl e)) + B.cost (fun t => f (.inr t)) := by
  simp [cost,blanks,sum,List.filter_map,Function.comp_def]

theorem no_blanks (f : Paint α) (p : ∀ e, f e ≠ none) : A.cost f = 0 := by
  have emp : A.blanks f = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun e m => p _ (A.blank.mp m)
  simp [cost,emp]

end Catalog
end Network
