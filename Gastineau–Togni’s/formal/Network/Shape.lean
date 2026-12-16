import Network.Labels

/-! Recover exactly the induced graph, including chords, in the
numbering used by the kernel test. -/
namespace Network.Net.Family.Panel.Numbering
open Packing.Local

variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {K : Panel L} (F : K.Numbering) {i j : Nat} {e : Edge} {ch : Graph}

theorem pair_adj (h : G.Adj (F.vertex i) (F.vertex j)) :
    G.Adj (F.vertex (edge i j).1) (F.vertex (edge i j).2) := by
  rcases edge_cases i j with eq|eq <;> rw [eq]
  · exact h
  · exact h.rev

theorem plain_edge (h : e ∈ base K.m F.word) : G.Adj (F.vertex e.1) (F.vertex e.2) := by
  rw [base_iff,F.length] at h
  rcases h with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩|⟨u,v,hu,link,rfl⟩
  · apply F.pair_adj
    unfold vertex
    rw [F.left hu,F.left (Nat.mod_lt _ K.npos),F.I.reduce]
    exact ⟨_,A.join _⟩
  · apply F.pair_adj
    unfold vertex
    rw [F.right,F.right,F.J.reduce]
    exact ⟨_,A.join _⟩
  · apply F.pair_adj
    unfold vertex
    rw [F.left hu,F.right]
    rw [F.read_left hu] at link
    have eq := Option.some.inj link
    have hv : v < K.m := by have := F.bound u; omega
    exact (L.link_arm (F.value hv eq)).adj

theorem record_side (hi : i < K.n+K.m) (hj : j < K.n+K.m)
    (h : A.next (F.pos i) = F.pos j) : edge i j ∈ base K.m F.word := by
  rw [base_iff,F.length]
  by_cases a : i < K.n
  · have h1 := Nat.mod_lt (i+1) K.npos
    have v : j = (i+1)%K.n := by
      apply F.pos_inj hj (by omega)
      rw [←h,F.left a,F.left h1,F.I.reduce]
      rfl
    exact .inl ⟨_,a,by rw [v]⟩
  · have h1 := Nat.mod_lt (i-K.n+1) K.mpos
    have w : i = K.n+(i-K.n) := by omega
    have s : F.pos i = F.J.slot (i-K.n) := if_neg a
    have v : j = K.n+(i-K.n+1)%K.m := by
      apply F.pos_inj hj (by omega)
      rw [←h,s,F.right,F.J.reduce]
      rfl
    exact .inr (.inl ⟨i-K.n,by omega,congr (congrArg edge w) v⟩)

theorem record_forward (hi : i < K.n) (hj : j < K.n+K.m)
    (h : L.layout.link (F.pos i) (F.pos j)) : edge i j ∈ base K.m F.word := by
  have bj : ¬ j < K.n := by
    intro b
    rw [F.left hi,F.left b] at h
    exact h.1 rfl
  have s : F.pos j = F.J.slot (j-K.n) := if_neg bj
  rw [F.left hi,s] at h
  have eq := F.write (i := i) (j := j-K.n) (by omega) h
  rw [base_iff,F.length]
  exact .inr (.inr ⟨i,j-K.n,hi,by rw [F.read_left hi,eq],
    congrArg (edge i) (show j = K.n+(j-K.n) by omega)⟩)

theorem record_link (hi : i < K.n+K.m) (hj : j < K.n+K.m)
    (h : L.layout.link (F.pos i) (F.pos j)) : edge i j ∈ base K.m F.word := by
  by_cases bi : i < K.n
  · exact F.record_forward bi hj h
  have bj : j < K.n := by
    apply Classical.byContradiction
    intro no
    have s : F.pos i = F.J.slot (i-K.n) := if_neg bi
    have t : F.pos j = F.J.slot (j-K.n) := if_neg no
    rw [s,t] at h
    exact h.1 rfl
  rw [edge_comm]
  exact F.record_forward bj hi (L.link_rev h)

theorem record (cords : ∀ e, e ∈ ch ↔ F.isChord e)
    (hi : i < K.n+K.m) (hj : j < K.n+K.m)
    (a : G.Adj (F.vertex i) (F.vertex j)) : edge i j ∈ base K.m F.word ++ ch := by
  apply List.mem_append.mpr
  rcases A.neighbors (F.pos i) a with eq | eq | eq
  · have h := A.node_inj eq
    left
    rw [edge_comm]
    exact F.record_side hj hi (by rw [h,A.np])
  · exact .inl (F.record_side hi hj (A.node_inj eq).symm)
  · by_cases side : (F.pos i).1 = (F.pos j).1
    · have chord : F.chord i j := ⟨hi,hj,side,eq.symm⟩
      exact .inr ((cords _).mpr chord.is_edge)
    · exact .inl (F.record_link hi hj ⟨side,eq.symm⟩)

theorem faithful (cords : ∀ e, e ∈ ch ↔ F.isChord e)
    (h : edge i j ∈ base K.m F.word ++ ch) : G.Adj (F.vertex i) (F.vertex j) := by
  have a : G.Adj (F.vertex (edge i j).1) (F.vertex (edge i j).2) := by
    rcases List.mem_append.mp h with t|t
    · exact F.plain_edge t
    · exact ((cords _).mp t).2.arm.adj
  rcases edge_cases i j with eq|eq <;> rw [eq] at a
  · exact a
  · exact a.rev

theorem chart_with : ∃ ch ∈ matchings (allowedChords K.m F.word),
    ∃ D : G.Chart K.area (F.word.length+K.m) (base K.m F.word ++ ch), D.ExactEdges ∧ D.v = F.vertex ∧ (∀ e, e ∈ ch ↔ F.isChord e) := by
  obtain ⟨ch,h,cords⟩ := F.chords
  refine ⟨ch,h,?_⟩
  rw [F.length]
  let D : G.Chart K.area (K.n+K.m) (base K.m F.word ++ ch) :=
    ⟨K.site,F.vertex,fun _ _ => F.inj,fun i _ => F.inside i,
      fun _ => F.cover,fun _ _ => F.record cords⟩
  exact ⟨D,fun _ _ _ _ => F.faithful cords,rfl,cords⟩

theorem chart : ∃ ch ∈ matchings (allowedChords K.m F.word),
    ∃ D : G.Chart K.area (F.word.length+K.m) (base K.m F.word ++ ch), D.ExactEdges := by
  obtain ⟨ch,h,D,ex,_⟩ := F.chart_with
  exact ⟨_,h,D,ex⟩

#print axioms chart
end Network.Net.Family.Panel.Numbering
