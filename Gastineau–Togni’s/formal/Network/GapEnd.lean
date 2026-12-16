import Network.GapSwap
import Network.GapShape

/-! Close the exceptional gap in the selection proof by a genuine
improvement in the host graph, with one of the two interior holes saved. -/
namespace Network.Net.Family
open Packing.Gaps Packing.Local

variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {M : Catalog E} {x : V} {e : E} {g : A.Slot} {d : C} {ban : A.Slot → Prop}

theorem Panel.paid (K : Panel L) (mf : G.Minimum M S.f) : G.Paid M K.area S.f := by
  obtain ⟨x,_,j⟩ := S.ends (S.uncolored K.a)
  exact ⟨⟨mf,K.common A.initial,S.hole K.a,S.hole K.b,fun eq => K.ne (S.injective eq),
    K.interior K.first (A.runs _).has,K.interior K.second (A.runs _).has,
    S.uncolored _,S.uncolored _,x,j.left⟩⟩

namespace Panel.Numbering
variable {K : Panel L} (F : K.Numbering)

theorem strict_chords (off : A.Outside (A.out (F.I.slot 0))) {ch : Graph}
    (cords : ∀ a, a ∈ ch ↔ F.isChord a) : possible ch = true := by
  apply List.all_eq_true.mpr
  intro e he
  have t := (cords e).mp he
  have nonzero : e.1 ≠ 0 := by
    intro eq
    have m := t.2.2.2.2
    rw [eq,F.left K.npos] at m
    apply off (F.pos e.2).1
    rw [m]
    exact A.on_node _
  simp [nonzero,F.consecutive t.2]

theorem impossible (mf : G.Minimum M S.f) (pe : G.Pendant x e) (off : A.Outside x)
    (at0 : A.out (F.I.slot 0) = x)
    (h : (L.layout.omitAt ban).Gap (F.I.slot 0) K.b) (origin : F.linked 2 0)
    (five : L.layout.Five K.b)
    (bad : ¬(L.layout.omitAt ban).Compatible (F.I.slot 0) K.b) : False := by
  have hm := F.five five
  have hw : F.word ∈ words := (F.pattern h origin hm bad).words_mem
  obtain ⟨ch,match',D,ex,verts,cords⟩ := F.chart_with
  have possible := F.strict_chords (at0.symm ▸ off) cords
  have ans : Answers (F.word.length+K.m) (base K.m F.word ++ ch)
      (unused (F.word.length+K.m) (base K.m F.word ++ ch)) := by
    rw [hm] at match' ⊢
    exact certified hw match' possible
  have out : ¬K.area x := by
    rintro ⟨p,_,eq⟩
    exact off _ (eq ▸ A.on_node p)
  have adj : G.Adj (D.v 0) x := by
    rw [verts,vertex,F.left K.npos,←at0]
    exact (A.on_arm _).adj
  obtain ⟨b,col⟩ := pe.ordinary S
  exact Chart.improve (K.paid mf) ex ans (by have := K.mpos; omega) adj out pe col

end Panel.Numbering

theorem Long.no_gap (L : A.Long) (hi : A.High) (mf : G.Minimum M S.f) (pe : G.Pendant x e)
    (off : A.Outside x) (at0 : A.out g = x)
    (h : (L.layout.omitAt ban).Gap g d)
    (iso : (L.layout.omitAt ban).Isolated d g.1) (five : L.layout.Five d)
    (bad : ¬(L.layout.omitAt ban).Compatible g d) : False := by
  obtain ⟨K,F,rfl,rfl,l⟩ := L.panel_at hi h iso
  exact F.impossible mf pe off at0 h l five bad

#print axioms Long.no_gap
end Network.Net.Family
