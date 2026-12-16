import Network.RootRank
import Network.Ports
import Network.GapTest

/-! The outside interchange in a rooted pair. Erase only the interior.
All vertices of the region are tips. The path starting at position zero
has a known second tip, namely the added leaf. -/
namespace Network.Net.Chart
open Hue Packing.Local Packing.Gaps
variable {V E : Type} {G : Net V E} {R : V → Prop} {n : Nat} {g : Graph}
  {D : G.Chart R n g} {u f : Paint E} {b : Hue} {x : V} {e : E}
  {s t i : Nat} {ports : List Nat}

structure Outside (D : G.Chart R n g) (u : Paint E) (b : Hue) : Prop where
  zero : 0 < n
  ne : X ≠ b
  proper : G.Proper u
  same : G.Common R u
  tip : ∀ i, i < n → G.Tip u X b (D.v i)
  tail : ∃ z, ¬R z ∧ G.Tip u X b z ∧
    ∀ y, G.Reach u X b y (D.v 0) → G.Reach u X b y z

theorem erase (hn : 0 < n) (pf : G.Proper f) (cf : G.Common R f)
    (a : G.Adj (D.v 0) x) (out : ¬R x) (h : G.Pendant x e) (he : f e = some b) :
    ∃ u, D.Outside u b ∧ ∀ d, ¬G.Interior R d → u d = f d := by
  classical
  obtain ⟨z,j,l⟩ := h.tip
  obtain ⟨p,k⟩ := a
  have inp := D.inside hn
  have np : ¬G.Interior R p := outer k.right out
  have pe : p ≠ e := by
    rintro rfl
    exact (D.site.good inp).1 ((k.rev.unique j) ▸ l)
  have fp := cf inp k.left np
  have ne := pf.diff k.right j.left pe fp he
  let v := fun d => if G.Interior R d then none else f d
  have keep : ∀ d, ¬G.Interior R d → v d = f d := fun _ t => if_neg t
  have old : ∀ {d a}, v d = some a → f d = some a := by
    intro d a eq
    unfold v at eq
    split at eq
    · contradiction
    exact eq
  have known : v e = some b := (keep _ (outer j.left out)).trans he
  have same : G.Common R v := fun _ _ r i t => (keep _ t).trans (cf r i t)
  refine ⟨v,⟨hn,ne,fun _ _ _ _ i j a b => pf i j (old a) (old b),same,?_,?_⟩,keep⟩
  · intro i hi
    right
    intro d ix col
    by_cases t : G.Interior R d
    · simp [v,t] at col
    exact ne (Option.some.inj ((same (D.inside hi) ix t).symm.trans col))
  have tip : G.Tip v X b z := by
    left
    intro d id eq
    rw [l _ _ id j.right,known] at eq
    exact ne (Option.some.inj eq.symm)
  refine ⟨z,fun hz => (D.site.good hz).1 l,tip,?_⟩
  intro y reach
  exact (reach.more ⟨_,k,.inl (same inp k.left np)⟩).more ⟨_,j,.inr known⟩

namespace Outside
variable (q : D.Outside u b)
include q

theorem initial (hi : i < n) (h : G.Reach u X b (D.v 0) (D.v i)) : i = 0 := by
  obtain ⟨z,oz,tz,trail⟩ := q.tail
  have hx := trail _ (Reach.self _ _ _ _ _)
  have diff : D.v 0 ≠ z := fun eq => oz (eq ▸ D.inside q.zero)
  rcases two_tips q.proper hx h (q.tip _ q.zero) tz (q.tip i hi) diff with eq|eq
  · exact D.inj hi q.zero eq
  exact False.elim (oz (eq ▸ D.inside hi))

theorem other (hs : s < n) (ns : s ≠ 0) :
    ¬ G.Reach u X b (D.v s) (D.v 0) := by
  intro h
  obtain ⟨z,oz,tz,trail⟩ := q.tail
  have diff := fun eq => ns (D.inj hs q.zero eq)
  rcases two_tips q.proper h (trail _ h) (q.tip _ hs) (q.tip _ q.zero) tz diff with eq|eq
  · exact oz (eq.symm ▸ D.inside hs)
  exact oz (eq.symm ▸ D.inside q.zero)

theorem partner (ls : D.ListsPorts ports) (hs : s < n) (ns : s ≠ 0)
    (count : (nbrs n g s).length = 2) :
    ∃ t ∈ ports, t ≠ 0 ∧ ∀ i ∈ ports, i < n →
      (G.Reach u X b (D.v s) (D.v i) ↔ i = s ∨ i = t) := by
  obtain ⟨e,is,oe⟩ := D.gate hs count
  by_cases hit : ∃ t ∈ ports, t < n ∧ t ≠ s ∧ G.Reach u X b (D.v s) (D.v t)
  · obtain ⟨t,mt,ht,nt,h⟩ := hit
    have nz : t ≠ 0 := by rintro rfl; exact q.other hs ns h
    have ne := fun eq => nt (D.inj ht hs (Eq.symm eq))
    refine ⟨t,mt,nz,?_⟩
    intro i _ hi
    constructor
    · intro r
      exact (two_tips q.proper h r (q.tip _ hs) (q.tip _ ht) (q.tip _ hi) ne).imp
        (D.inj hi hs) (D.inj hi ht)
    rintro (rfl|rfl)
    · exact Reach.self _ _ _ _ _
    exact h
  refine ⟨s,ls hs is oe,ns,?_⟩
  intro i mi hi
  constructor
  · exact fun r => .inl (Classical.byContradiction fun no => hit ⟨i,mi,hi,no,r⟩)
  rintro (rfl|rfl) <;> exact Reach.self _ _ _ _ _

end Outside
end Network.Net.Chart
