import Selection.Base

/-!
Geometry and parity arguments shared by all three types of cycles.
-/
namespace Selection

variable {V C : Type}

theorem otherwise {P Q : Prop} (h : ¬ P → Q) : P ∨ Q :=
  (Classical.em P).elim Or.inl (fun hn => .inr (h hn))

/-- The set described by P contains at most two elements. -/
def Small (P : V → Prop) := ∀ x y z, P x → P y → P z → x = y ∨ x = z ∨ y = z

theorem small_fiber {P : V → Prop} {x y : V} (sub : ∀ p, P p → p = x ∨ p = y) :
    Small P := by
  intro p q r hp hq hr
  have h1 := sub _ hp
  have h2 := sub _ hq
  have h3 := sub _ hr
  grind

namespace Board
variable (b : Board V C)

theorem backward (P : V → Prop) {x y : V} (ho : b.own x = b.own y)
    (hx : P x) (step : ∀ z, b.own z = b.own x → P z → P (b.prev z)) : P y := by
  apply Classical.byContradiction
  intro hy
  apply (b.forward (fun z => ¬ P z) ho.symm hy _ : ¬P x) hx
  intro z hz hn hn'
  apply hn
  simpa using step _ (((b.onext z).trans hz).trans ho.symm) hn'

theorem boundary (P : V → Prop) {x y : V} (ho : b.own x = b.own y)
    (hx : P x) (hy : ¬ P y) : ∃ z, b.own z = b.own x ∧ P z ∧ ¬ P (b.next z) := by
  apply Classical.byContradiction
  intro h
  apply hy
  apply b.forward P ho hx
  exact fun z hz hp => Classical.byContradiction fun hn => h ⟨z,hz,hp,hn⟩

theorem boundary_rev (P : V → Prop) {x y : V} (ho : b.own x = b.own y)
    (hx : P x) (hy : ¬ P y) : ∃ z, b.own z = b.own x ∧ P z ∧ ¬ P (b.prev z) := by
  apply Classical.byContradiction
  intro h
  apply hy
  apply b.backward P ho hx
  exact fun z hz hp => Classical.byContradiction fun hn => h ⟨z,hz,hp,hn⟩

theorem avoid_two (r : b.Rules) (c : C) (P : V → Prop) (hs : Small P)
    (touch : ∀ x, P x → b.Linked x ∨ b.Shared x) :
    ∃ e, b.own e = c ∧ ∀ x, b.Hit e x → ¬ P x := by
  obtain ⟨x,hx,h⟩ := b.same_shade c P
  by_cases h1 : P x
  · have h2 := h.mp h1
    refine ⟨b.next (b.next x), by simp [hx], ?_⟩
    intro y hy h3
    have hn := hs x (b.next x) y h1 h2 h3
    rcases hy with rfl | rfl
    · exact hn.elim (b.len1 x).symm (fun h' =>
        h'.elim (b.len2 x).symm (b.len1 _).symm)
    · exact hn.elim (b.len1 x).symm (fun h' =>
        h'.elim (r.len3 (touch x h1)).symm (b.len2 _).symm)
  · refine ⟨x,hx,?_⟩
    rintro y (rfl | rfl)
    · exact h1
    · exact fun h2 => h1 (h.mpr h2)

def Independent (c : C) (P : V → Prop) :=
  ∀ {x y}, b.own x = c → b.Adj x y → P x → P y → False

/-- An independent set of unavailable vertices plus a matching of
forbidden edges cannot cover an odd cycle unless some forbidden edge
has both outer neighbors unavailable. -/
theorem free_edge (c : C) (P F : V → Prop)
    (ind : b.Independent c P)
    (matching : ∀ x, b.own x = c → F x → ¬ F (b.next x))
    (flank : ∀ x, b.own x = c → F x → P (b.prev x) → P (b.next (b.next x)) → False) :
    ∃ e, b.own e = c ∧ (∀ x, b.Hit e x → ¬ P x) ∧ ¬ F e := by
  apply Classical.byContradiction
  intro h
  have must : ∀ x, b.own x = c → ¬ P x → ¬ P (b.next x) → F x := by
    intro x ho hx hn
    apply Classical.byContradiction
    intro nf
    exact h ⟨x,ho,fun _ hx' => hx'.elim (fun he => he.symm ▸ hx)
      (fun he => he.symm ▸ hn),nf⟩
  obtain ⟨x,hx,iff⟩ := b.same_shade c P
  have h1 : ¬ P x := fun hy => ind hx (b.adj_next _) hy (iff.mp hy)
  have h2 : ¬ P (b.next x) := fun hy => h1 (iff.mpr hy)
  have f := must _ hx h1 h2
  apply flank _ hx f
  · apply Classical.byContradiction
    intro hl
    have ho := (b.oprev x).trans hx
    have g := must _ ho hl (by simpa using h1)
    exact (matching _ ho g) (by simpa using f)
  · exact Classical.byContradiction fun hr =>
      matching _ hx f (must _ ((b.onext x).trans hx) h2 hr)

theorem link_gap_or_dense (r : b.Rules) {x y : V} (xy : b.link x y) :
    (∃ p u, b.own p = b.own x ∧ b.own u = b.own y ∧ b.link p u ∧
      ¬ b.Linked (b.next p) ∧ ¬ b.Linked (b.next (b.next p))) ∨
    (b.Dense (b.own x) ∧ ∀ p u, b.own p = b.own x → b.link p u → b.own u = b.own y) := by
  apply otherwise
  intro h
  let toY := fun p => ∃ u, b.link p u ∧ b.own u = b.own y
  have cover : ∀ z, b.own z = b.own x → toY z ∨ toY (b.next z) := by
    intro z hz
    apply b.forward (fun p => toY p ∨ toY (b.next p)) hz.symm (.inl ⟨_,xy,rfl⟩)
    intro p hp hy
    rcases hy with ⟨u,hpu,hu⟩ | hnext
    · by_cases hq : b.Linked (b.next p)
      · obtain ⟨v,hv⟩ := hq
        exact .inl ⟨v,hv,(r.target (.inl (b.adj_next p)) hpu hv).symm.trans hu⟩
      · have hs : b.Linked (b.next (b.next p)) :=
          Classical.byContradiction fun hn => h ⟨p,u,hp,hu,hpu,hq,hn⟩
        obtain ⟨v,hv⟩ := hs
        exact .inr ⟨v,hv,(r.target (.inr (b.two_next p)) hpu hv).symm.trans hu⟩
    · exact .inl hnext
  constructor
  · intro z hz
    rcases cover z hz with ⟨v,hv,_⟩ | ⟨v,hv,_⟩
    · exact .inl ⟨v,hv⟩
    · exact .inr ⟨v,hv⟩
  · intro p u hp hu
    rcases cover p hp with ⟨v,hv,hv'⟩ | ⟨v,hv,hv'⟩
    · exact (congrArg b.own (r.link_fun hu hv)).trans hv'
    · exact (r.target (.inl (b.adj_next _)) hu hv).trans hv'

theorem dense_info (r : b.Rules) {c : C} (hd : b.Dense c) :
    b.rank c = 2 ∧ (∀ x, b.own x = c → ¬b.Shared x ∧ ¬b.mark x) ∧
    ∃ d, b.Partner c d ∧ ∀ p q, b.own p = c → b.link p q → b.own q = d := by
  obtain ⟨x,hx⟩ := b.point c
  have one : ∃ p q, b.own p = c ∧ b.link p q := by
    rcases hd _ hx with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact ⟨_,_,hx,hq⟩
    · exact ⟨_,_,(b.onext _).trans hx,hq⟩
  obtain ⟨p,q,hp,hq⟩ := one
  refine ⟨hp ▸ r.link_top hq,?_,b.own q,⟨p,q,hp,rfl,hq⟩,?_⟩
  · intro z hz
    rcases hd z hz with h | h
    · exact ⟨fun s => (r.shared_free s).1 h,fun m => r.mark_free m h⟩
    · exact ⟨r.link_adj (b.adj_sym (b.adj_next z)) h,
        fun m => (r.mark_adj (b.adj_next z) m).1 h⟩
  · rcases b.link_gap_or_dense r hq with ⟨s,u,hs,_,_,h1,h2⟩ | h
    · exact False.elim ((hd _ (((b.onext s).trans hs).trans hp)).elim h1 h2)
    · exact fun z v hz => h.2 _ _ (hz.trans hp.symm)

theorem not_aside {c : C} (hs : ¬ b.Dense c) : ¬ b.SetAside c := fun h => hs h.1

theorem clean_top (r : b.Rules) {x : V} (hx : b.rk x = 2) (ns : ¬ b.Down x) :
    ¬ b.Shared x := by
  rintro ⟨y,hy⟩
  have h := r.meet_diff hy
  have hu : b.rk y ≤ 2 := b.bound _
  exact ns ⟨y,hy,by omega⟩

theorem meet_uniq (r : b.Rules) {x y z : V} (h : b.meet x y) (h' : b.meet x z)
    (hcol : b.rk y = b.rk z) : y = z :=
  Classical.byContradiction fun hn => r.meet_diff (r.meet_clique (r.meet_sym h) h' hn) hcol

theorem binary (r : b.Rules) {x y u v : V} (ha : b.Adj x y)
    (hu : b.meet x u) (hv : b.meet y v) :
    (∀ t, b.meet x t → t = u) ∧ (∀ t, b.meet u t → t = x) := by
  have h1 : ∀ t, b.meet x t → t = u := fun _ h =>
    b.meet_uniq r h hu ((r.adj_types ha h hv).trans (r.adj_types ha hu hv).symm)
  refine ⟨h1,?_⟩
  intro t ht
  apply Classical.byContradiction
  intro hn
  have mt := r.meet_clique hu ht (Ne.symm hn)
  exact r.meet_diff ht (congrArg b.rk (h1 t mt).symm)

theorem conflict_sym (r : b.Rules) {e f : V} (h : b.Conflict e f) : b.Conflict f e := by
  rcases h with h | h | ⟨p,q,he,h,hf⟩
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr ⟨q,p,hf,r.meet_sym h,he⟩)

end Board
end Selection
