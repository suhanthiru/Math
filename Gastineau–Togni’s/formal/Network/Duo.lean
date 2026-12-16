import Network.Ports
import Network.Short

/-! Isolated pairs of dense cycles in the high coloring. -/
namespace Network.Net.Family
variable {V E C : Type} {G : Net V E} {S T : G.State C} {A : Family S}

/-- The pair is ordered only so that one side can be numbered first. -/
structure Duo (L : A.Long) where
  high : A.High
  a : C
  b : C
  left : L.layout.Dense a
  right : L.layout.Dense b
  part : L.layout.Partner a b

variable {L : A.Long} {k l : C} {p q : A.Slot} {x y z : V} {e d : E}

namespace Duo
variable (K : Duo L)

def ofIndex (k : C) := k = K.a ∨ k = K.b
def area (x : V) := ∃ p : A.Slot, K.ofIndex p.1 ∧ A.node p = x

theorem first : K.ofIndex K.a := .inl rfl
theorem second : K.ofIndex K.b := .inr rfl

theorem ne : K.a ≠ K.b := by
  obtain ⟨p,q,hp,hq,h⟩ := K.part
  exact fun eq => h.1 (hp.trans (eq.trans hq.symm))

def swap : Duo L where
  high := K.high
  a := K.b
  b := K.a
  left := K.right
  right := K.left
  part := by
    obtain ⟨p,q,hp,hq,h⟩ := K.part
    exact ⟨_,_,hq,hp,L.link_rev h⟩

theorem long_left : 5 ≤ (A.ring K.a).n := by
  obtain ⟨p,q,hp,_,h⟩ := K.part
  have touch : A.Interacts p.1 := ⟨_,_,.inl (L.direct h)⟩
  exact L K.a ((show p.1 = K.a from hp) ▸ touch)

theorem swap_area : K.swap.area = K.area := by
  funext x
  apply propext
  exact ⟨fun ⟨p,h,e⟩ => ⟨p,h.symm,e⟩,fun ⟨p,h,e⟩ => ⟨p,h.symm,e⟩⟩

theorem dense (h : K.ofIndex k) : L.layout.Dense k := by
  rcases h with rfl|rfl
  · exact K.left
  · exact K.right

theorem hue (h : K.ofIndex k) : A.hue k = Hue.X :=
  Hue.inj (L.layout.dense_info (L.rules K.high) (K.dense h)).1

theorem quiet (h : K.ofIndex p.1) : ¬ L.layout.Shared p ∧ ¬L.layout.mark p :=
  (L.layout.dense_info (L.rules K.high) (K.dense h)).2.1 p rfl

theorem target (hp : p.1 = K.a) (h : L.layout.link p q) : q.1 = K.b := by
  obtain ⟨d,_,all⟩ := (L.layout.dense_info (L.rules K.high) K.left).2.2
  obtain ⟨u,v,hu,hv,uv⟩ := K.part
  exact (all p q hp h).trans ((all _ _ hu uv).symm.trans hv)

theorem closed (hp : K.ofIndex p.1) (h : L.layout.link p q) : K.ofIndex q.1 := by
  rcases hp with a | b
  · exact .inr (K.target a h)
  · exact .inl (K.swap.target b h)

theorem from_node (h : K.ofIndex p.1) : K.area (A.node p) := ⟨_,h,rfl⟩
theorem index (h : K.area (A.node p)) : K.ofIndex p.1 := by
  obtain ⟨q,t,eq⟩ := h
  exact A.node_inj eq ▸ t

theorem from_on (h : K.ofIndex k) (m : (A.ring k).On x) : K.area x := by
  obtain ⟨i,rfl⟩ := m
  exact ⟨⟨k,i⟩,h,rfl⟩

theorem interior (h : K.ofIndex k) (m : (A.ring k).Has e) : G.Interior K.area e :=
  fun _ ix => K.from_on h ((A.ring k).has_on m ix)

theorem identify (J : Duo L) (hx : K.area x) (jx : J.area x) : K.area = J.area := by
  obtain ⟨p,hp,rfl⟩ := hx
  have jp := J.index jx
  have share : ∀ (D F : Duo L), D.ofIndex p.1 → F.ofIndex p.1 →
      ∀ k, D.ofIndex k → F.ofIndex k := by
    intro D F dp fp k dk
    have both : ∀ (U : Duo L), U.a = p.1 → U.ofIndex k → F.ofIndex k := by
      intro U eq uk
      rcases uk with h|h
      · rw [h,eq]; exact fp
      · obtain ⟨s,t,hs,ht,st⟩ := U.part
        change s.1 = U.a at hs
        change t.1 = U.b at ht
        have ns : F.ofIndex s.1 := (hs.trans eq).symm ▸ fp
        rw [h,← ht]
        exact F.closed ns st
    rcases dp with a|b
    · exact both D a.symm dk
    · exact both D.swap b.symm dk.symm
  funext v
  apply propext
  exact ⟨fun ⟨q,t,eq⟩ => ⟨q,share K J hp jp _ t,eq⟩,
    fun ⟨q,t,eq⟩ => ⟨q,share J K jp hp _ t,eq⟩⟩

theorem isolate (hp : K.ofIndex p.1) (near : G.Close (A.node p) (A.node q)) :
    K.ofIndex q.1 := by
  by_cases eq : p.1 = q.1
  · exact eq ▸ hp
  rcases L.conflict eq (L.layout.left p) (L.layout.left q) near with
    ⟨r,s,hr,rs,hs⟩ | ⟨r,s,hr,rs,hs⟩ | ⟨r,s,hr,rs,hs⟩
  · have er : r.1 = p.1 := L.layout.hit_own hr
    have es : s.1 = q.1 := L.layout.near_own hs
    exact es ▸ K.closed (er.symm ▸ hp) rs
  · have er : r.1 = q.1 := L.layout.hit_own hr
    have es : s.1 = p.1 := L.layout.near_own hs
    exact er ▸ K.closed (es.symm ▸ hp) (L.link_rev rs)
  · have er : r.1 = p.1 := L.layout.hit_own hr
    exact False.elim ((K.quiet (p := r) (er.symm ▸ hp)).1 ⟨_,rs⟩)

theorem spread (hx : K.area x) (hy : (A.ring k).On y) (close : G.Close x y) :
    K.area y := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨i,rfl⟩ := hy
  exact K.from_node (p := ⟨k,i⟩) (K.isolate (q := ⟨k,i⟩) hp close)

theorem boundary (h : K.ofIndex p.1) (i : G.I (A.node p) e) (no : ¬G.Interior K.area e) :
    e = (A.ring p.1).spoke p.2 :=
  (A.ring p.1).out_edge _ i (fun m => no (K.interior h m))

theorem common (pt : A.Prepared T) : G.Common K.area T.f := by
  rintro x e ⟨p,h,rfl⟩ i no
  rw [K.boundary h i no,(pt.runs _).spoke_color,K.hue h]

theorem site : G.Site K.area := by
  constructor
  · rintro x ⟨p,h,rfl⟩
    refine ⟨(A.on_arm p).not_leaf,?_⟩
    rintro ⟨z,adj,leaf⟩
    rcases A.neighbors p adj with rfl|rfl|rfl
    · exact (A.on_arm _).not_leaf leaf
    · exact (A.on_arm _).not_leaf leaf
    · exact (K.quiet (p := p) h).2 leaf
  · rintro x e d ⟨p,h,rfl⟩ i j he hd
    exact (K.boundary h i he).trans (K.boundary h j hd).symm
  · rintro x y z ⟨p,h,rfl⟩ ⟨q,t,rfl⟩ no a b
    have arm : ∀ s : A.Slot, K.ofIndex s.1 → G.Adj (A.node s) z → z = A.out s := by
      intro s hs hsz
      rcases A.neighbors s hsz with rfl|rfl|rfl
      · exact False.elim (no (K.from_node (p := A.prev s) hs))
      · exact False.elim (no (K.from_node (p := A.next s) hs))
      · rfl
    apply Classical.byContradiction
    exact fun ne => (K.quiet (p := p) h).1 ⟨q,ne,(arm p h a).symm.trans (arm q t b)⟩

end Duo

theorem Long.duo (L : A.Long) (hi : A.High) (h : L.layout.SetAside k) :
    ∃ K : Duo L, K.ofIndex k := by
  obtain ⟨a,l,h,b⟩ := h
  exact ⟨⟨hi,k,l,a,b,h⟩,.inl rfl⟩

end Network.Net.Family
