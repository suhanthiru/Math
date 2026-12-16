import Network.Subcubic
import Network.Embedding

/-! Geometry of the leaf completion. -/
namespace Network.Subcubic
open Packing.Local
variable {V E : Type} {G : Subcubic V E} {x y : V} {e : E} {t : Tip V} {v : Vert V}

theorem live (G : Subcubic V E) (x : V) : G.pad.Live (.inl x) := by
  have ne : G.padded x ≠ [] := fun h => by have := G.padded_len x; simp [h] at this
  obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil _ ne
  exact ⟨a,m⟩

theorem tip_leaf (G : Subcubic V E) (t : Tip V) : G.pad.Leaf (.inr t) :=
  fun _ _ => new_leaf

theorem attached (h : t.2 ∈ G.spare t.1) :
    G.pad.Join (.inl t.1) (.inr t) (.inr t) :=
  ⟨port.mpr ⟨rfl,h⟩,⟨rfl,h⟩,by simp⟩

theorem old_adj : G.pad.Adj (.inl x) (.inl y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨a,i,j,k⟩
    have ne : x ≠ y := fun h => k (congrArg Sum.inl h)
    cases a with
    | inl e => exact ⟨e,original.mp i,original.mp j,ne⟩
    | inr t => exact False.elim (ne ((port.mp i).1.trans (port.mp j).1.symm))
  · rintro ⟨a,i,j,k⟩
    exact ⟨.inl a,original.mpr i,original.mpr j,fun h => k (Sum.inl.inj h)⟩

theorem old_close : G.pad.Close (.inl x) (.inl y) ↔ G.Close x y := by
  constructor
  · rintro (eq|a|⟨u,p,q⟩)
    · exact .inl (Sum.inl.inj eq)
    · exact .inr (.inl (old_adj.mp a))
    cases u with
    | inl z => exact .inr (.inr ⟨z,old_adj.mp p,old_adj.mp q⟩)
    | inr t =>
      obtain ⟨e,j⟩ := p
      obtain ⟨d,k⟩ := q
      have ed := G.tip_leaf t _ _ j.right k.left
      subst d
      exact .inl (Sum.inl.inj (k.unique j.rev))
  · rintro (rfl|a|⟨z,p,q⟩)
    · exact .inl rfl
    · exact .inr (.inl (old_adj.mpr a))
    · exact .inr (.inr ⟨_,old_adj.mpr p,old_adj.mpr q⟩)

theorem connected (conn : G.Connected) : G.pad.Connected := by
  intro P start step y hy
  have reach : ∀ x, P (.inl x) := by
    refine conn (fun v => P (.inl v)) ?_ (fun _ _ a => step (old_adj.mpr a))
    obtain ⟨x,⟨e,i⟩,h⟩ := start
    cases x with
    | inl x => exact ⟨x,h⟩
    | inr t =>
      change G.inc (.inr t) e at i
      exact ⟨_,step ⟨_,(attached i.2).rev⟩ h⟩
  cases y with
  | inl x => exact reach _
  | inr t =>
    obtain ⟨e,i⟩ := hy
    change G.inc (.inr t) e at i
    exact step ⟨_,attached i.2⟩ (reach t.1)

theorem full (notMarked : ¬G.pad.Marked (.inl x)) : (G.row x).length = 3 := by
  have emp : G.spare x = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i m
    have j : G.pad.Join (.inl x) (.inr (x,i)) (.inr (x,i)) :=
      attached (t := (x,i)) m
    exact notMarked ⟨_,⟨_,j⟩,G.tip_leaf _⟩
  have len := G.spare_len x
  have le := G.degree x
  rw [emp,List.length_nil] at len
  omega

def unpad : Vert V → V
  | .inl x => x
  | .inr t => t.1

theorem old_nonleaf (h : ¬G.pad.Leaf v) : (Sum.inl (unpad v) : Vert V) = v := by
  cases v with
  | inl x => rfl
  | inr t => exact False.elim (h (G.tip_leaf _))

theorem core_iso {n : Nat} {g : Graph} (conn : G.Connected) (U : G.pad.Model n g)
    (fi : Packing.Local.full n g = true) (pos : 0 < n) : G.Isomorphic n g := by
  have no : ∀ i, i < n → (Sum.inl (unpad (U.v i)) : Vert V) = U.v i :=
    fun _ hi => old_nonleaf
      (U.saturated hi (List.all_eq_true.mp fi _ (List.mem_range.mpr hi))).2.1
  refine ⟨fun i => unpad (U.v i),?_,?_,?_⟩
  · intro i j hi hj h
    exact U.inj hi hj ((no i hi).symm.trans ((congrArg Sum.inl h).trans (no j hj)))
  · intro x
    obtain ⟨i,hi,eq⟩ := U.whole fi pos (connected conn) _ (G.live x)
    exact ⟨i,hi,congrArg unpad eq⟩
  · intro i j hi hj
    rw [←old_adj,no i hi,no j hj]
    exact ⟨U.reflect fi hi hj,U.preserve hi hj⟩

theorem pad_model {n : Nat} {g : Graph} (h : G.Isomorphic n g) : Nonempty (G.pad.Model n g) := by
  obtain ⟨v,inj,_,adj⟩ := h
  exact ⟨fun i => .inl (v i),fun _ _ hi hj eq => inj hi hj (Sum.inl.inj eq),
    fun _ _ hi hj e => old_adj.mpr ((adj hi hj).mpr e)⟩

theorem exception_iff (conn : G.Connected) : G.pad.Exceptional ↔ G.Exceptional := by
  constructor
  · rintro (hp|ht)
    · obtain ⟨U⟩ := hp
      exact .inl (core_iso conn U fullP (by decide))
    · obtain ⟨U⟩ := ht
      exact .inr (core_iso conn U fullT (by decide))
  · exact fun h => h.imp pad_model pad_model

#print axioms exception_iff
end Network.Subcubic
