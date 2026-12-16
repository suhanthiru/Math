import Std

/-!
A graph-independent version of finite-table gluing. A row contains all
its data, including any hidden double occurrences. Only the chosen interface
map is used in matching rows. The last assertion is preservation of every
integer-valued histogram under this operation.
-/
namespace Glue
open List

variable {A B M : Type}

theorem reorder [DecidableEq B] (port : B → M) (want : List M) (rows : List B)
    (hp : want.Perm (rows.map port)) :
    ∃ arranged : List B, arranged.Perm rows ∧ arranged.map port = want := by
  induction want generalizing rows with
  | nil =>
    cases rows with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons x xs =>
      have impossible := hp.length_eq
      simp at impossible
  | cons tag rest ih =>
    have hm : tag ∈ rows.map port := hp.mem_iff.mp (by simp)
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hm
    subst tag
    have front := List.perm_cons_erase hb
    have t : (port b :: rest).Perm (port b :: ((rows.erase b).map port)) :=
      hp.trans (front.map port)
    obtain ⟨ys, ysperm, ystag⟩ := ih (rows.erase b) t.cons_inv
    exact ⟨b :: ys, (ysperm.cons b).trans front.symm, by simp [ystag]⟩

theorem glue [DecidableEq B] [DecidableEq M]
    (parents : List A) (children : List B) (outgoing : A → M) (incoming : B → M)
    (same : ∀ m, (parents.map outgoing).count m = (children.map incoming).count m) :
    ∃ chosen : List B,
      chosen.Perm children ∧
      chosen.map incoming = parents.map outgoing ∧
      (∀ (stat : B → Nat) (k : Nat),
        (chosen.map stat).count k = (children.map stat).count k) := by
  obtain ⟨zs, p, s⟩ := reorder incoming (parents.map outgoing) children
    (List.perm_iff_count.mpr same)
  exact ⟨zs, p, s, fun stat k => (p.map stat).count k⟩

/-- Applying a common projection to the two boundaries preserves
    compatibility. This allows merging parallel labels after matching. -/
theorem project [DecidableEq M] (a b : List M) (h : ∀ m, a.count m = b.count m)
    (f : M → Nat) (k : Nat) :
    (a.map f).count k = (b.map f).count k :=
  ((List.perm_iff_count.mpr h).map f).count k

#print axioms glue
#print axioms project
end Glue
