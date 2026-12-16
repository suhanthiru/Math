import Network.Glue
import Packing.Certificates

/-!
Edge-list semantics. A chart names the vertices of a region by
0,...,n-1. It need only record a supergraph for checking a coloring.
The relation for a named exception will require inclusion as well.
-/
namespace Packing.Local

variable {a b i j k n : Nat} {e d : Edge} {g : Graph} {c : List Nat}

theorem edge_comm (i j : Nat) : edge i j = edge j i := by
  simp only [edge]
  split <;> split <;> first | rfl | (congr 1 <;> omega)

theorem edge_cases (i j : Nat) : edge i j = (i,j) ∨ edge i j = (j,i) := by
  unfold edge
  split <;> simp

@[simp] theorem mem_ends : i ∈ ends e ↔ i = e.1 ∨ i = e.2 := by simp [ends]

theorem touched : touches e i = true ↔ i ∈ ends e := by
  simp only [touches,Bool.or_eq_true,beq_iff_eq,mem_ends]
  grind

theorem mem_edge (i j : Nat) : i ∈ ends (edge i j) ∧ j ∈ ends (edge i j) := by
  rcases edge_cases i j with he | he <;> simp [he]

theorem split_edge {L : List (Edge × Nat)} (ok : checkPairs g L = true)
    {p q : Edge × Nat} (h : p ∈ L) (k : q ∈ L) (ne : p ≠ q) :
    pairOK g p q = true ∨ pairOK g q p = true := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    change (L.all (pairOK g x) && checkPairs g L) = true at ok
    rw [Bool.and_eq_true,List.all_eq_true] at ok
    rcases List.mem_cons.mp h with rfl | hp
    · exact .inl (ok.1 _ ((List.mem_cons.mp k).resolve_left ne.symm))
    rcases List.mem_cons.mp k with rfl | kq
    · exact .inr (ok.1 _ hp)
    · exact ih ok.2 hp kq

theorem disjoint_ends (h : disjoint e d = true) (hi : i ∈ ends e) (hj : j ∈ ends d) :
    i ≠ j := by
  intro eq
  subst j
  have := touched.mpr hj
  rw [mem_ends] at hi
  simp only [disjoint,Bool.not_eq_true',Bool.or_eq_false_iff] at h
  grind

theorem packing_data (h : packing g c = true) : g.length = c.length ∧ c.count 3 ≤ 2 ∧
    (∀ a ∈ c, a ≤ 3) ∧ checkPairs g (g.zip c) = true := by
  simpa [packing,List.all_eq_true,and_assoc] using h

theorem zip_entry (le : g.length = c.length) (h : e ∈ g) : ∃ t, (e,t) ∈ g.zip c := by
  have m : e ∈ (g.zip c).map Prod.fst := by rw [List.map_fst_zip (Nat.le_of_eq le)]; exact h
  obtain ⟨⟨x,t⟩,mem,rfl⟩ := List.mem_map.mp m
  exact ⟨t,mem⟩

theorem marked_count (le : g.length = c.length) :
    ((g.zip c).filter fun p => p.2 == 3).length = c.count 3 := by
  have he := List.map_snd_zip (l₁ := g) (l₂ := c) (Nat.le_of_eq le.symm)
  conv => rhs; rw [←he]
  simp [List.count_eq_length_filter,List.filter_map,Function.comp_def]

end Packing.Local

namespace Network.Net
open Packing.Local

variable {V E : Type} (G : Net V E) (R : V → Prop)

structure Site : Prop where
  good : ∀ ⦃x⦄, R x → ¬G.Leaf x ∧ ¬G.Marked x
  single : ∀ ⦃x e d⦄, R x → G.I x e → G.I x d →
    ¬G.Interior R e → ¬G.Interior R d → e = d
  privateEnds : ∀ ⦃x y z⦄, R x → R y → ¬R z → G.Adj x z → G.Adj y z → x = y

structure Chart (n : Nat) (g : Graph) where
  site : G.Site R
  v : Nat → V
  inj : ∀ ⦃i j⦄, i < n → j < n → v i = v j → i = j
  inside : ∀ ⦃i⦄, i < n → R (v i)
  cover : ∀ ⦃x⦄, R x → ∃ i, i < n ∧ v i = x
  reflect : ∀ ⦃i j⦄, i < n → j < n → G.Adj (v i) (v j) → edge i j ∈ g

variable {G R} {n : Nat} {g : Graph} {c : List Nat}
  {i j k : Nat} {x y : V} {e d : E} {p q : Edge × Nat}

namespace Chart
variable (D : G.Chart R n g)

theorem not_adj (hi : i < n) (hj : j < n) (h : far2 g i j = true) :
    D.v i ≠ D.v j ∧ ¬G.Adj (D.v i) (D.v j) := by
  simp [far2] at h
  exact ⟨fun he => h.1 (D.inj hi hj he),fun a => h.2 (D.reflect hi hj a)⟩

theorem not_close (hi : i < n) (hj : j < n) (h : far3 g i j = true) :
    ¬ G.Close (D.v i) (D.v j) := by
  rw [far3,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨ne,no⟩ := D.not_adj hi hj h.1
  rintro (eq|a|⟨z,az,bz⟩)
  · exact ne eq
  · exact no a
  by_cases t : R z
  · obtain ⟨k,hk,rfl⟩ := D.cover t
    have hz := h.2 _ (D.reflect hi hk az)
    have he := touched.mpr (mem_edge i k).1
    simp only [he,Bool.not_true,Bool.false_or,List.all_eq_true] at hz
    exact (D.not_adj hk hj (hz _ (mem_edge i k).2)).2 bz
  · exact ne (D.site.privateEnds (D.inside hi) (D.inside hj) t az bz.rev)

/-- A row of a zipped certificate attached to an actual edge. -/
structure Row (c : List Nat) (e : E) (p : Edge × Nat) : Prop where
  mem : p ∈ g.zip c
  left : p.1.1 < n
  right : p.1.2 < n
  join : G.Join (D.v p.1.1) e (D.v p.1.2)

theorem lookup (le : g.length = c.length) (r : G.Interior R e) (i : G.I x e) :
    ∃ p, D.Row c e p := by
  obtain ⟨y,j⟩ := G.other i
  obtain ⟨u,hu,rfl⟩ := D.cover (r _ i)
  obtain ⟨v,hv,rfl⟩ := D.cover (r _ j.right)
  obtain ⟨a,mem⟩ := zip_entry le (D.reflect hu hv ⟨_,j⟩)
  rcases edge_cases u v with he | he
  · rw [he] at mem; exact ⟨_,mem,hu,hv,j⟩
  · rw [he] at mem; exact ⟨_,mem,hv,hu,j.rev⟩

variable {D}

theorem Row.bound (h : D.Row c e p) (ok : packing g c = true) : p.2 ≤ 3 :=
  (packing_data ok).2.2.1 _ (List.of_mem_zip h.mem).2

theorem Row.index (h : D.Row c e p) (i : G.I x e) : ∃ j ∈ Packing.Local.ends p.1, j < n ∧ D.v j = x := by
  rcases h.join.all i with he | he
  · exact ⟨_,mem_ends.mpr (.inl rfl),h.left,he.symm⟩
  · exact ⟨_,mem_ends.mpr (.inr rfl),h.right,he.symm⟩

theorem Row.touches_at (h : D.Row c e p) (hi : i < n) (ix : G.I (D.v i) e) :
    touches p.1 i = true := by
  obtain ⟨j,m,hj,eq⟩ := h.index ix
  rw [D.inj hj hi eq] at m
  exact touched.mpr m

theorem Row.diff (h : D.Row c e p) (k : D.Row c d q) (ne : e ≠ d) : p ≠ q := by
  rintro rfl
  exact ne (h.join.same k.join)

theorem Row.plain (h : D.Row c e p) (k : D.Row c d q) (eq : p.2 = q.2)
    (a : p.2 ≠ 3) (ok : pairOK g p q = true) (i : G.I x e) (j : G.I x d) : False := by
  have dis : disjoint p.1 q.1 = true := by simpa [pairOK,←eq,a] using ok
  obtain ⟨u,hu,bu,eu⟩ := h.index i
  obtain ⟨v,hv,bv,ev⟩ := k.index j
  exact disjoint_ends dis hu hv (D.inj bu bv (eu.trans ev.symm))

theorem Row.unique (h : D.Row c e p) (k : D.Row c d q) (eq : p.2 = q.2)
    (a : p.2 ≠ 3) (ok : packing g c = true) (i : G.I x e) (j : G.I x d) : e = d := by
  apply Classical.byContradiction
  intro ne
  rcases split_edge (packing_data ok).2.2.2 h.mem k.mem (h.diff k ne) with m | m
  · exact h.plain k eq a m i j
  · exact k.plain h eq.symm (eq ▸ a) m j i

theorem Row.special (h : D.Row c e p) (k : D.Row c d q) (a : p.2 = 3)
    (b : q.2 = 3) (ok : pairOK g p q = true) : G.Far e d := by
  simp [pairOK,a,b,List.all_eq_true] at ok
  intro x i y j
  obtain ⟨u,hu,bu,rfl⟩ := h.index i
  obtain ⟨v,hv,bv,rfl⟩ := k.index j
  apply D.not_close bu bv
  rcases mem_ends.mp hu with rfl|rfl <;> rcases mem_ends.mp hv with rfl|rfl <;> grind

theorem Row.far (h : D.Row c e p) (k : D.Row c d q) (a : p.2 = 3)
    (b : q.2 = 3) (ok : packing g c = true) (ne : e ≠ d) : G.Far e d := by
  rcases split_edge (packing_data ok).2.2.2 h.mem k.mem (h.diff k ne) with m | m
  · exact h.special k a b m
  · exact (k.special h b a m).rev

end Chart
end Network.Net
