import Network.Distance

/-!
Counting defects. A catalog lists every label once. The same edge
catalog can be used before and after a reduction, since unused labels
are free to have an ordinary color.
-/
namespace Network

structure Catalog (α : Type) where
  all : List α
  nodup : all.Nodup
  mem : ∀ a, a ∈ all

namespace Lists
variable {α : Type}

theorem size {l m : List α} (nd : l.Nodup) (sub : l ⊆ m) :
    l.length ≤ m.length ∧ (m.length ≤ l.length → m.Nodup ∧ m ⊆ l) := by
  classical
  induction m generalizing l with
  | nil =>
    have h : l = [] := by
      cases l with
      | nil => rfl
      | cons x t => exact False.elim (List.not_mem_nil (sub (List.mem_cons.mpr (.inl rfl))))
    simp [h]
  | cons x t ih =>
    by_cases h : x ∈ l
    · have s : l.erase x ⊆ t := by
        intro v hv
        have ne : v ≠ x := fun eq => nd.not_mem_erase (eq ▸ hv : x ∈ l.erase x)
        exact (List.mem_cons.mp (sub (List.mem_of_mem_erase hv))).resolve_left ne
      obtain ⟨small,eq⟩ := ih (nd.erase x) s
      have pos := List.length_pos_of_mem h
      have len := List.length_erase_of_mem h
      rw [List.length_cons]
      refine ⟨by omega,?_⟩
      intro le
      obtain ⟨un,inside⟩ := eq (by omega)
      refine ⟨List.nodup_cons.mpr ⟨fun ht => nd.not_mem_erase (inside ht),un⟩,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h
      · exact List.mem_of_mem_erase (inside hv)
    · have s : l ⊆ t := by
        intro v hv
        exact (List.mem_cons.mp (sub hv)).resolve_left (fun eq => h (eq ▸ hv))
      have bound := (ih nd s).1
      rw [List.length_cons]
      exact ⟨by omega,fun _ => False.elim (by omega)⟩

theorem strict {l m : List α} (nd : l.Nodup) (sub : l ⊆ m)
    {x : α} (h : x ∈ m) (notin : x ∉ l) : l.length < m.length := by
  have s := size nd sub
  exact Nat.lt_of_not_ge (fun le => notin ((s.2 le).2 h))

theorem ofFn_inj {n : Nat} {f : Fin n → α} (nd : (List.ofFn f).Nodup) :
    Function.Injective f := by
  have neq : ∀ i j : Fin n, i.val < j.val → f i ≠ f j := by
    intro i j lt
    have hi : i.val < (List.ofFn f).length := by simp
    have hj : j.val < (List.ofFn f).length := by simp
    change List.Pairwise (· ≠ ·) (List.ofFn f) at nd
    have hh := (List.pairwise_iff_getElem.mp nd) _ _ hi hj lt
    simpa using hh
  intro i j he
  apply Fin.ext
  have ni : ¬i.val < j.val := fun h => neq i j h he
  have nj : ¬j.val < i.val := fun h => neq j i h he.symm
  omega

end Lists

def Catalog.fin (n : Nat) : Catalog (Fin n) where
  all := List.ofFn id
  nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp
    omega
  mem := fun a => List.mem_ofFn.mpr ⟨a,rfl⟩

namespace Catalog
variable {E : Type} (M : Catalog E)

def blanks (f : Paint E) := M.all.filter fun e => decide (f e = none)
def cost (f : Paint E) := (M.blanks f).length

@[simp] theorem blank {f : Paint E} {e : E} : e ∈ M.blanks f ↔ f e = none := by
  simp [blanks,M.mem]

theorem nodup_blanks (f : Paint E) : (M.blanks f).Nodup :=
  M.nodup.sublist List.filter_sublist

/-- A list of newly allowed defects replaces a duplicate-free list of
old ones. The payment list may include a surviving defect. -/
theorem budget {f g : Paint E} (lost added : List E)
    (nd : lost.Nodup) (old : ∀ e ∈ lost, f e = none)
    (sub : ∀ e, g e = none → e ∈ added ∨ f e = none ∧ e ∉ lost) :
    M.cost g + lost.length ≤ M.cost f + added.length := by
  classical
  let rest := (M.blanks g).filter fun e => decide (e ∉ added)
  have good : ∀ e ∈ rest, f e = none ∧ e ∉ lost := by
    intro e h
    obtain ⟨m,no⟩ := List.mem_filter.mp h
    exact (sub _ (M.blank.mp m)).resolve_left (of_decide_eq_true no)
  have s : M.blanks g ⊆ added ++ rest := by
    intro e h
    by_cases a : e ∈ added
    · exact List.mem_append.mpr (.inl a)
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨h,decide_eq_true a⟩))
  have s' : lost ++ rest ⊆ M.blanks f := by
    intro e h
    apply M.blank.mpr
    rcases List.mem_append.mp h with m | m
    · exact old _ m
    · exact (good _ m).1
  have nd' : (lost ++ rest).Nodup := by
    refine List.nodup_append.mpr ⟨nd,(M.nodup_blanks g).sublist List.filter_sublist,?_⟩
    intro x hx y hy he
    exact (good y hy).2 (he ▸ hx)
  have hg := (Lists.size (M.nodup_blanks g) s).1
  have hf := (Lists.size nd' s').1
  rw [List.length_append] at hg hf
  unfold cost
  omega

end Catalog

namespace Net
variable {V E : Type} (G : Net V E) (M : Catalog E)

def Minimum (f : Paint E) := G.Proper f ∧ ∀ g, G.Proper g → M.cost f ≤ M.cost g

def Solved := ∀ f, G.Proper f → ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f

theorem minimum : ∃ f, G.Minimum M f := by
  have empty : G.Proper (fun _ => none) := by
    intro x e d a _ _ h; contradiction
  obtain ⟨⟨f,p⟩,m⟩ := minimize (fun g : {h // G.Proper h} => M.cost g.val) ⟨_,empty⟩
  exact ⟨f,p,fun g pg => m ⟨g,pg⟩⟩

variable {G M} {f : Paint E}

theorem Minimum.exact (h : G.Minimum M f) : G.Exact (Fin (M.cost f)) := by
  intro g t pg cov
  have sub : M.blanks g ⊆ List.ofFn t := fun _ m => List.mem_ofFn.mpr (cov _ (M.blank.mp m))
  have small : (List.ofFn t).length ≤ (M.blanks g).length := by
    rw [List.length_ofFn]
    exact h.2 _ pg
  obtain ⟨nd,fromt⟩ := (Lists.size (M.nodup_blanks g) sub).2 small
  exact ⟨fun i => M.blank.mp (fromt (List.mem_ofFn.mpr ⟨i,rfl⟩)),Lists.ofFn_inj nd⟩

def Minimum.state (h : G.Minimum M f) : G.State (Fin (M.cost f)) where
  f := f
  hole := (M.blanks f).get
  opt := h.exact
  proper := h.1
  covers _ he := List.mem_iff_get.mp (M.blank.mpr he)

theorem State.cost_le {n : Nat} (T : G.State (Fin n)) (M : Catalog E) : M.cost T.f ≤ n := by
  have sub : M.blanks T.f ⊆ List.ofFn T.hole :=
    fun _ m => List.mem_ofFn.mpr (T.covers _ (M.blank.mp m))
  simpa [Catalog.cost] using (Lists.size (M.nodup_blanks _) sub).1

theorem Minimum.best (h : G.Minimum M f) :
    ∃ (S : G.State (Fin (M.cost f))) (A : Family S), A.High ∧ G.Pinned f S.f :=
  Family.best h.state (Catalog.fin _).all (Catalog.fin _).mem

theorem Minimum.finish {g : Paint E} (h : G.Minimum M f) (pg : G.Packing g)
    (cost : M.cost g ≤ M.cost f) : G.Solved M :=
  fun u pu => ⟨g,pg,Nat.le_trans cost (h.2 u pu)⟩

theorem Minimum.sparse (h : G.Minimum M f) {S : G.State (Fin (M.cost f))} {A : Family S}
    (hi : A.High) (long : A.Long) (work : ∀ k, ¬long.layout.SetAside k) : G.Solved M := by
  obtain ⟨T,pack⟩ := long.no_dense_pairs hi (Catalog.fin _).all (Catalog.fin _).mem work
  exact h.finish pack (T.cost_le M)

#print axioms Minimum.sparse
end Net
end Network
