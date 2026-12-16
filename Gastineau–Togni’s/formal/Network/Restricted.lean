import Network.RootRank

/-! Constraints on a position whose spoke leads to a root outside the
rings. The path through the root to its pendant edge offers its color. -/
namespace Network.Net.Family
open Hue
variable {V E C : Type} {G : Net V E} {S T : G.State C} {A : Family S}
    {H : Catalog C} {x z g y v : V} {e i : E} {b c : Hue} {k l : C}

structure Restricted (A : Family S) (x : V) (e : E) (b : Hue) (k : C) (g : V) : Prop where
  root : G.Pendant x e
  out : A.Outside x
  col : S.f e = some b
  arm : (A.ring k).Arm g x

namespace Restricted

theorem diff (h : A.Restricted x e b k g) : A.hue k ≠ b := by
  obtain ⟨z,j,l⟩ := h.root.tip
  obtain ⟨i,r⟩ := h.arm.adj
  apply S.proper.diff r.right j.left _ (h.arm.hue (A.runs k) r) h.col
  intro eq
  subst i
  exact h.arm.not_leaf (r.rev.unique j ▸ l)

theorem path (h : A.Restricted x e b k g) (j : G.Join x e z) (l : G.Leaf z)
    (pt : A.Prepared T) (m : G.Missing T.f g b) :
    G.Closed T.f (A.hue k) b (fun p => p = g ∨ p = x ∨ p = z) := by
  obtain ⟨i,r⟩ := h.arm.adj
  have col := (pt.pinned j.right l).trans h.col
  exact Closed.pair T.proper r j (h.arm.hue (pt.runs k) r) col m (l.miss j.right col h.diff.symm)

/-- An offer at the neighboring position can use just one color, even
though its original path need not include a second ring. -/
theorem offer (h : A.Restricted x e b k g) (s : (A.ring k).Side g y)
    {I : C → Prop} (o : A.Offer I k y c) (ne : A.hue k ≠ c) : b = c := by
  apply Classical.byContradiction
  intro bc
  obtain ⟨z,j,l⟩ := h.root.tip
  obtain ⟨no,Q,qy,zone,prep⟩ := o
  obtain ⟨W,pw,jw,mg,my,_⟩ := A.initial.at_edge k s (show Tri (A.hue k) b c from ⟨h.diff,ne,bc⟩)
  obtain ⟨T,pt,loc,cl⟩ := prep W pw
  have gap : G.Join g (T.hole k) y := by rw [loc.hole k no]; exact jw
  have mg' := mg.transport (loc.same g s.onL no)
  have my' := my.transport (loc.same y s.onR no)
  apply T.two_changes gap mg' my' (h.path j l pt mg') (cl my') (.inl rfl) qy
  rintro t (rfl|rfl|rfl) q
  · exact Zone.sep (I := fun _ => False) (.inl rfl) (zone _ q) s id no (fun _ a => a.elim)
  · exact Zone.sep (I := fun _ => False) (.inr (.inl ⟨h.out,h.arm⟩))
      (zone _ q) s id no (fun _ a => a.elim)
  · rcases zone _ q with eq | ⟨_,t⟩ | ⟨u,_,on'⟩
    · exact (A.ring k).on_not_leaf s.onR (eq ▸ l)
    · obtain ⟨d,ad⟩ := t.adj
      obtain rfl := l d e ad.right j.right
      exact h.out k (ad.rev.unique j.rev ▸ s.onR)
    · exact A.leaf_out l _ on'

theorem plain (h : A.Restricted x e b k g) (s : (A.ring k).Side g y) :
    ¬ A.Mark k y ∧ ∀ l, ¬ A.Direct k y l := by
  have tr := complete h.diff
  exact ⟨fun m => tr.2.2 (h.offer s (m.offer tr.2.1) tr.2.1),
    fun _ d => tr.2.2 (h.offer s (d.offer tr.2.1) tr.2.1)⟩

#print axioms plain
end Restricted
end Network.Net.Family
