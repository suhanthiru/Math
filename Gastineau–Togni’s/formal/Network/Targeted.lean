import Network.RootInduction
import Network.Components

/-! One specified marked vertex in each component. The avoidances
survive reassembly. At equal cost all pendant colors are preserved. -/
namespace Network.Net
variable {V E : Type} {G : Net V E} {P U : V → Prop} {M : Catalog E}

def Separated (G : Net V E) (U : V → Prop) :=
  ∀ x, G.Live x → U x → G.Marked x ∧ ∀ y, G.Live y → U y → x ≠ y →
    ∃ P : V → Prop, G.Part P ∧ P x ∧ ¬P y

def Targeted (G : Net V E) (M : Catalog E) (U : V → Prop) :=
  ∀ f, G.Proper f → ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f ∧
    (M.cost f ≤ M.cost g → G.Pinned f g) ∧ ∀ x, U x → G.Avoid x g

theorem Part.separated (h : G.Part P) (s : G.Separated U) : h.net.Separated U := by
  intro x lx ux
  obtain ⟨liv,px⟩ := h.live.mp lx
  obtain ⟨⟨z,a,t⟩,apart⟩ := s x liv ux
  refine ⟨⟨z,h.adj px a,h.leaf t⟩,?_⟩
  intro y ly uy ne
  obtain ⟨Q,q,qx,qy⟩ := apart y (h.live.mp ly).1 uy ne
  refine ⟨Q,?_,qx,qy⟩
  rintro u v ⟨e,uv⟩
  exact q ⟨e,uv.left.1,uv.right.1,uv.ne⟩

theorem Part.together (h : G.Part P) (yes : h.net.Targeted M U)
    (no : h.compl.net.Targeted M U) : G.Targeted M U := by
  classical
  intro f pf
  let A := G.Interior P
  let full : Paint E := fun _ => some Hue.X
  let u := mix A f full
  let v := mix A full f
  have pos : ∀ ⦃x e⦄, P x → G.I x e → A e := fun _ _ p i => h.fill i p
  have neg : ∀ ⦃x e⦄, ¬P x → G.I x e → ¬A e := fun _ _ q i => outer i q
  have pu : h.net.Proper u := by
    rintro x e d t ⟨i,p⟩ ⟨j,_⟩ a b
    exact @pf x e d t i j (by simpa [u,mix,pos p i] using a) (by simpa [u,mix,pos p j] using b)
  have pv : h.compl.net.Proper v := by
    rintro x e d t ⟨i,p⟩ ⟨j,_⟩ a b
    exact @pf x e d t i j (by simpa [v,mix,neg p i] using a) (by simpa [v,mix,neg p j] using b)
  obtain ⟨s,ps,cs,ks,hs⟩ := yes u pu
  obtain ⟨t,pt,ct,kt,ht⟩ := no v pv
  let g := mix A s t
  have left : ∀ ⦃x e⦄, P x → G.I x e → g e = s e := fun _ _ p i => if_pos (pos p i)
  have right : ∀ ⦃x e⦄, ¬P x → G.I x e → g e = t e := fun _ _ p i => if_neg (neg p i)
  have pg : G.Packing g := by
    constructor
    · intro x e d a i j ca cb
      by_cases p : P x
      · exact @ps.1 x e d a ⟨i,p⟩ ⟨j,p⟩ ((left p i).symm.trans ca) ((left p j).symm.trans cb)
      · exact @pt.1 x e d a ⟨i,p⟩ ⟨j,p⟩ ((right p i).symm.trans ca) ((right p j).symm.trans cb)
    · intro e b x i
      by_cases p : P x
      · exact h.safe ps left p i b
      · exact h.compl.safe pt right p i b
  have c : M.cost u + M.cost v = M.cost f + 0 :=
    (mix_cost M A f full).trans (by rw [Catalog.no_blanks M full (fun _ => Option.some_ne_none _)])
  have d : M.cost g + M.cost (mix A t s) = M.cost s + M.cost t := mix_cost M A s t
  refine ⟨g,pg,by omega,?_,?_⟩
  · intro small x d i leaf
    by_cases p : P x
    · exact (left p i).trans ((ks (by omega) ⟨i,p⟩ (h.leaf leaf)).trans (if_pos (pos p i)))
    · exact (right p i).trans ((kt (by omega) ⟨i,p⟩ (h.compl.leaf leaf)).trans (if_neg (neg p i)))
  intro x ux e he y iy
  by_cases p : P y
  · have r := hs x ux ((left p iy).symm.trans he) y ⟨iy,p⟩
    exact ⟨r.1,fun a => r.2 (h.adj p a)⟩
  have r := ht x ux ((right p iy).symm.trans he) y ⟨iy,p⟩
  exact ⟨r.1,fun a => r.2 (h.compl.adj p a)⟩

theorem not_live_avoid {x : V} (out : ¬G.Live x) (f : Paint E) : G.Avoid x f := by
  intro e _ y iy
  exact ⟨fun eq => out ⟨_,eq ▸ iy⟩,fun ⟨_,j⟩ => out ⟨_,j.right⟩⟩

theorem Rooted.targeted (test : CheckedTable) (N : Catalog V) (M : Catalog E)
    (h : G.Rooted) (s : G.Separated U) : G.Targeted M U := by
  apply Classical.byContradiction
  intro bad
  let Bad := fun H : Net V E => H.Rooted ∧ H.Separated U ∧ ¬H.Targeted M U
  obtain ⟨⟨H,roots,sep,fail⟩,best⟩ := minimize (fun H : {K // Bad K} => H.val.order N)
    ⟨G,h,s,bad⟩
  have ok : ∀ K : Net V E, K.Rooted → K.Separated U → K.order N < H.order N →
      K.Targeted M U := by
    intro K k q lt
    exact Classical.byContradiction (fun no => Nat.not_le_of_lt lt (best ⟨K,k,q,no⟩))
  by_cases c : H.Connected
  · apply fail
    intro f pf
    by_cases any : ∃ x, H.Live x ∧ U x
    · obtain ⟨x,lx,ux⟩ := any
      obtain ⟨⟨z,⟨e,j⟩,leaf⟩,apart⟩ := sep _ lx ux
      obtain ⟨g,pg,le,ag,pin⟩ := (root_prescribed test N M c
        (show H.Pendant x e from ⟨_,j,leaf⟩)).use pf
      refine ⟨g,pg,le,pin,?_⟩
      intro y uy
      by_cases ly : H.Live y
      · have same : x = y := by
          apply Classical.byContradiction
          intro ne
          obtain ⟨D,d,dx,dy⟩ := apart _ ly uy ne
          exact dy (c D ⟨_,lx,dx⟩ d y ly)
        exact same ▸ ag
      exact not_live_avoid ly _
    obtain ⟨g,pg,le,pin⟩ := (roots.solve test N M).use pf
    exact ⟨_,pg,le,pin,fun x ux => not_live_avoid (fun l => any ⟨_,l,ux⟩) g⟩
  apply c
  intro Q yes part x lx
  apply Classical.byContradiction
  intro nx
  have a : H.Part Q := part
  have lt := a.smaller N ⟨_,lx,nx⟩
  have lt' := a.compl.smaller N ⟨_,yes.choose_spec.1,fun h => h yes.choose_spec.2⟩
  exact fail (a.together (ok _ (a.rooted roots) (a.separated sep) lt)
    (ok _ (a.compl.rooted roots) (a.compl.separated sep) lt'))

#print axioms Rooted.targeted
end Network.Net
