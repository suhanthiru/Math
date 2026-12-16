import Network.Contract

/-! Connectedness and endpoint distances through a contraction. -/
namespace Network.Net.Fan
variable {V E : Type} {G : Net V E} {R : V → Prop}
  (F : G.Fan R) {x y z : V} {e d : E}

noncomputable def proj (x : V) : V := by classical exact if R x then F.b else x

theorem pin (h : R x) : F.proj x = F.b := by simp [proj,h]
theorem same (h : ¬R x) : F.proj x = x := by simp [proj,h]

theorem cross (h : R x) (t : ¬R y) (i : G.I x e) (j : G.I y e) :
    F.graph.Join F.b e y := by
  obtain ⟨a,eq⟩ := F.exit t j h i
  rw [eq]
  exact F.hub a

theorem edge (h : ¬G.Interior R e) (i : G.I x e) : F.graph.I (F.proj x) e := by
  by_cases r : R x
  · rw [F.pin r]
    apply F.at_b.mpr
    apply Classical.byContradiction
    exact fun no => h (fun y j => Classical.byContradiction fun t => no (F.exit t j r i).1)
  · rw [F.same r]
    exact (F.outside r).mpr i

theorem proj_adj (a : G.Adj x y) : F.proj x = F.proj y ∨ F.graph.Adj (F.proj x) (F.proj y) := by
  obtain ⟨e,j⟩ := a
  by_cases h : G.Interior R e
  · exact .inl ((F.pin (h _ j.left)).trans (F.pin (h _ j.right)).symm)
  by_cases eq : F.proj x = F.proj y
  · exact .inl eq
  · exact .inr ⟨e,F.edge h j.left,F.edge h j.right,eq⟩

theorem proj_close (h : G.Close x y) : F.graph.Close (F.proj x) (F.proj y) := by
  rcases h with rfl | a | ⟨z,a,b⟩
  · exact .inl rfl
  · exact (F.proj_adj a).imp_right Or.inl
  rcases F.proj_adj a with eq | ha
  · rw [eq]
    exact (F.proj_adj b).imp_right Or.inl
  rcases F.proj_adj b with eq | hb
  · rw [←eq]
    exact .inr (.inl ha)
  exact .inr (.inr ⟨_,ha,hb⟩)

theorem proj_safe (h : ¬G.Interior R e) (se : F.graph.SafeEdge e) : G.SafeEdge e := by
  intro x i
  obtain ⟨nonleaf,nomark⟩ := se _ (F.edge h i)
  constructor
  · by_cases t : R x
    · exact F.full _ t
    · rw [F.same t] at nonleaf
      exact fun l => nonleaf (F.leaf t l)
  · rintro ⟨y,a,hl⟩
    have t : ¬R y := fun r => F.full y r hl
    have hly : F.graph.Leaf (F.proj y) := by rw [F.same t]; exact F.leaf t hl
    rcases F.proj_adj a with eq | ha
    · exact nonleaf (eq.symm ▸ hly)
    · exact nomark ⟨_,ha,hly⟩

theorem proj_far (h : ¬G.Interior R e) (k : ¬G.Interior R d)
    (ff : F.graph.Far e d) : G.Far e d :=
  fun _ i _ j c => ff _ (F.edge h i) _ (F.edge k j) (F.proj_close c)

theorem connected (conn : G.Connected) : F.graph.Connected := by
  intro P start step v hv
  have atCenter : P F.b := by
    obtain ⟨x,⟨e,i⟩,px⟩ := start
    by_cases h : R x
    · by_cases eq : x = F.b
      · exact eq ▸ px
      obtain ⟨a,he⟩ := F.at_tip h eq i
      subst x
      exact step ⟨_,(F.hub a).rev⟩ px
    have reach : ∀ y, G.Live y → P (F.proj y) := by
      refine conn (fun z => P (F.proj z)) ⟨x,⟨e,(F.outside h).mp i⟩,?_⟩ ?_
      · change P (F.proj x)
        rw [F.same h]; exact px
      · intro u w a pu
        rcases F.proj_adj a with eq | hw
        · rw [←eq]; exact pu
        · exact step hw pu
    rw [←F.pin F.center] -- project the old center
    exact reach _ (F.live _ F.center)
  obtain ⟨e,i⟩ := hv
  by_cases h : R v
  · by_cases eq : v = F.b
    · rw [eq]; exact atCenter
    obtain ⟨a,he⟩ := F.at_tip h eq i
    rw [he]
    exact step ⟨_,F.hub a⟩ atCenter
  have reach : ∀ y, G.Live y → P (F.proj y) := by
    refine conn (fun z => P (F.proj z)) ⟨F.b,F.live _ F.center,?_⟩ ?_
    · change P (F.proj F.b)
      rw [F.pin F.center]; exact atCenter
    · intro u w a pu
      rcases F.proj_adj a with eq | hw
      · rw [←eq]; exact pu
      · exact step hw pu
  have old : G.Live v := ⟨e,(F.outside h).mp i⟩
  simpa [F.same h] using reach v old

end Network.Net.Fan
