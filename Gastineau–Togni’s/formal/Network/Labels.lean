import Network.Window
import Network.Polygon

/-! A single set of labels for both rings. -/
namespace Network.Net.Family.Panel.Numbering
open Packing.Local

variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {K : Panel L} (F : K.Numbering) {i j : Nat} {p : A.Slot}

def pos (i : Nat) : A.Slot := if i < K.n then F.I.slot i else F.J.slot (i-K.n)
def vertex (i : Nat) : V := A.node (F.pos i)

theorem left (hi : i < K.n) : F.pos i = F.I.slot i := if_pos hi
@[simp] theorem right (i : Nat) : F.pos (K.n+i) = F.J.slot i := by
  simp [pos,show ¬ K.n+i < K.n by omega]

theorem in_pair (i : Nat) : K.ofIndex (F.pos i).1 := by
  unfold pos
  split
  · exact K.first
  · exact K.second

theorem inside (i : Nat) : K.area (F.vertex i) := K.from_node (F.in_pair i)

theorem pos_inj (hi : i < K.n+K.m) (hj : j < K.n+K.m) (eq : F.pos i = F.pos j) : i = j := by
  unfold pos at eq
  split at eq <;> split at eq
  · exact F.I.inj (by assumption) (by assumption) eq
  · exact False.elim (K.ne (congrArg Sigma.fst eq))
  · exact False.elim (K.ne (congrArg Sigma.fst eq.symm))
  · have h := F.J.inj (i := i-K.n) (j := j-K.n)
      (show i-K.n < K.m by omega) (show j-K.n < K.m by omega) eq
    omega

theorem inj (hi : i < K.n+K.m) (hj : j < K.n+K.m) (eq : F.vertex i = F.vertex j) : i = j :=
  F.pos_inj hi hj (A.node_inj eq)

theorem onto (hp : K.ofIndex p.1) : ∃ i, i < K.n+K.m ∧ F.pos i = p := by
  rcases hp with h|h
  · obtain ⟨i,hi,rfl⟩ := F.I.all h
    exact ⟨_,Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _),F.left hi⟩
  · obtain ⟨i,hi,rfl⟩ := F.J.all h
    exact ⟨_,Nat.add_lt_add_left hi _,F.right _⟩

theorem cover {x : V} (h : K.area x) : ∃ i, i < K.n+K.m ∧ F.vertex i = x := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨i,hi,rfl⟩ := F.onto hp
  exact ⟨i,hi,rfl⟩

theorem eq_side (eq : (F.pos i).1 = (F.pos j).1) : i < K.n ↔ j < K.n := by
  unfold pos at eq
  have ne := K.ne
  split at eq <;> split at eq <;> simp only [Index.own] at eq <;> grind

theorem read_left (hi : i < K.n) : F.word[i]? = some (F.code i) := by
  simp [word,hi]

theorem slot_loose (hi : i < K.n+K.m) (h : ¬L.layout.Linked (F.pos i)) :
    loose F.word i = true := by
  unfold loose
  rw [F.length]
  split
  next hx =>
    rw [F.read_left hx]
    have zero : F.code i = 0 := by
      apply Classical.byContradiction
      intro no
      obtain ⟨j,_,link,_⟩ := F.read no
      rw [F.left hx] at h
      exact h ⟨_,link⟩
    simp [zero]
  next hx =>
    have hj : i-K.n < K.m := by omega
    have eq : F.pos i = F.J.slot (i-K.n) := if_neg hx
    rw [eq] at h
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨j,_,v⟩ := List.mem_map.mp (List.contains_iff_mem.mp yes)
    rw [show i+1-K.n=i-K.n+1 by omega] at v
    exact h ⟨_,L.link_rev (F.value hj v)⟩

/-- A chord is a spoke whose two slots belong to the same ring. -/
def chord (i j : Nat) :=
  i < K.n+K.m ∧ j < K.n+K.m ∧ (F.pos i).1 = (F.pos j).1 ∧ A.out (F.pos i) = F.vertex j

def isChord (e : Edge) := e.1 < e.2 ∧ F.chord e.1 e.2

variable {F}

theorem chord.arm (h : F.chord i j) :
    (A.ring (F.pos i).1).Arm (F.vertex i) (F.vertex j) := by
  rw [←h.2.2.2]
  exact A.on_arm _

theorem chord.rev (h : F.chord i j) : F.chord j i :=
  ⟨h.2.1,h.1,h.2.2.1.symm,
    (A.on_arm _).unique (A.other_arm h.arm (A.on_node (F.pos j)))⟩

theorem chord.loose (h : F.chord i j) : Packing.Local.loose F.word i = true := by
  apply F.slot_loose h.1
  rintro ⟨q,l⟩
  have eq : F.pos j = q := A.node_inj (h.2.2.2.symm.trans l.2)
  exact l.1 (h.2.2.1.trans (congrArg Sigma.fst eq))

theorem chord.unique (h : F.chord i j) {k : Nat} (u : F.chord i k) : j = k :=
  F.inj h.2.1 u.2.1 (h.2.2.2.symm.trans u.2.2.2)

theorem chord.is_edge (h : F.chord i j) : F.isChord (edge i j) := by
  have ne : i ≠ j := fun eq => h.arm.ne (congrArg F.vertex eq)
  unfold edge
  split
  · exact ⟨show i < j by omega,h⟩
  · exact ⟨show j < i by omega,h.rev⟩

theorem isChord.allowed {e : Edge} (h : F.isChord e) : e ∈ allowedChords K.m F.word := by
  rw [candidate_iff,F.length]
  exact ⟨⟨h.2.1,h.2.loose⟩,⟨h.2.2.1,h.2.rev.loose⟩,h.1,F.eq_side h.2.2.2.1⟩

theorem isChord.at_end {e : Edge} (h : F.isChord e) (m : i ∈ Packing.Local.ends e) :
    ∃ j, F.chord i j ∧ e = edge i j := by
  have eq : e = edge e.1 e.2 := by rw [edge,if_pos (Nat.le_of_lt h.1)]
  rcases mem_ends.mp m with rfl|rfl
  · exact ⟨_,h.2,eq⟩
  · exact ⟨_,h.2.rev,eq.trans (edge_comm _ _)⟩

theorem isChord.apart {e d : Edge} (h : F.isChord e) (t : F.isChord d) (ne : e ≠ d) :
    disjoint e d = true := by
  apply apart_edges
  intro k a b
  obtain ⟨u,c,eq⟩ := h.at_end a
  obtain ⟨v,p,ed⟩ := t.at_end b
  rw [c.unique p] at eq
  exact ne (eq.trans ed.symm)

theorem chords (F : K.Numbering) :
    ∃ ch ∈ matchings (allowedChords K.m F.word), ∀ e, e ∈ ch ↔ F.isChord e := by
  obtain ⟨ch,m,h⟩ := all_matchings F.isChord (fun _ _ a b => a.apart b) (allowedChords K.m F.word)
  exact ⟨_,m,fun e => ⟨fun t => ((h e).mp t).2,fun t => (h e).mpr ⟨t.allowed,t⟩⟩⟩

end Network.Net.Family.Panel.Numbering
