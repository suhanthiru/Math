import Network.Induction
import Network.Catalogs

/-!
Disconnected auxiliary graphs. If every nonempty union of components
has a leaf, the prescribed-color theorem applies separately on each
component. All edge and vertex labels are retained, even unused ones.
-/
namespace Network.Net

variable {V E : Type} (G : Net V E)

/-- A union of components. -/
def Part (P : V → Prop) := ∀ ⦃x y⦄, G.Adj x y → P x → P y

def Rooted := ∀ P : V → Prop, G.Part P → (∃ v, G.Live v ∧ P v) →
    ∃ v, G.Live v ∧ P v ∧ G.Leaf v

namespace Part
variable {G} {P : V → Prop} {x y z : V} {e d : E} {f g : Paint E}
  (h : G.Part P)

include h in
theorem compl : G.Part (fun x => ¬ P x) := by
  rintro p q ⟨a,j⟩ np pq
  exact np (h ⟨a,j.rev⟩ pq)

include h in
theorem fill (ix : G.I x e) (px : P x) : G.Interior P e := by
  intro y iy
  by_cases he : x = y
  · exact he ▸ px
  exact h ⟨e,ix,iy,he⟩ px

def net : Net V E where
  I x e := G.I x e ∧ P x
  ends := by
    rintro x e ⟨i,p⟩
    obtain ⟨y,ne,iy,both⟩ := G.ends i
    exact ⟨y,ne,⟨iy,h ⟨_,i,iy,ne⟩ p⟩,fun z iz => both _ iz.1⟩
  simple := fun ne i j k l => G.simple ne i.1 j.1 k.1 l.1
  cubic := by
    rintro x e d ⟨ie,p⟩ ⟨id,_⟩ ne
    obtain ⟨t,it,et,dt,all⟩ := G.cubic ie id ne
    exact ⟨t,⟨it,p⟩,et,dt,fun a ia => all _ ia.1⟩

theorem live : h.net.Live x ↔ G.Live x ∧ P x :=
  ⟨fun ⟨a,i,p⟩ => ⟨⟨a,i⟩,p⟩,fun ⟨⟨a,i⟩,p⟩ => ⟨a,i,p⟩⟩

theorem leaf (i : G.Leaf x) : h.net.Leaf x :=
  fun _ _ ia ib => i _ _ ia.1 ib.1

theorem adj (p : P x) (a : G.Adj x y) : h.net.Adj x y := by
  have q := h a p
  obtain ⟨e,j⟩ := a
  exact ⟨e,⟨j.left,p⟩,⟨j.right,q⟩,j.ne⟩

theorem close (p : P x) (c : G.Close x y) : P y ∧ h.net.Close x y := by
  rcases c with rfl|j|⟨z,a,b⟩
  · exact ⟨p,.inl rfl⟩
  · exact ⟨h j p,.inr (.inl (h.adj p j))⟩
  · exact ⟨h b (h a p),.inr (.inr ⟨z,h.adj p a,h.adj (h a p) b⟩)⟩

theorem smaller (N : Catalog V) (outside : ∃ x, G.Live x ∧ ¬P x) :
    h.net.order N < G.order N := by
  obtain ⟨z,l,out⟩ := outside
  have nd : (h.net.vertices N).Nodup := N.nodup.sublist List.filter_sublist
  exact Lists.strict nd
    (fun _ m => G.vertices_mem.mpr (h.live.mp (h.net.vertices_mem.mp m)).1)
    (G.vertices_mem.mpr l) (fun m => out (h.live.mp (h.net.vertices_mem.mp m)).2)

theorem rooted (all : G.Rooted) : h.net.Rooted := by
  rintro Q q ⟨x,l,m⟩
  obtain ⟨lx,px⟩ := h.live.mp l
  have part : G.Part (fun y => P y ∧ Q y) :=
    fun _ _ a r => ⟨h a r.1,q (h.adj r.1 a) r.2⟩
  obtain ⟨v,lv,⟨pv,qv⟩,f⟩ := all _ part ⟨x,lx,px,m⟩
  exact ⟨v,h.live.mpr ⟨lv,pv⟩,qv,h.leaf f⟩

/-- Transfer one side's packing guarantees to a joint coloring. -/
theorem safe (p : h.net.Packing f) (agree : ∀ ⦃v a⦄, P v → G.I v a → g a = f a)
    (px : P x) (ix : G.I x e) (b : g e = none) :
    ¬G.Leaf x ∧ ¬G.Marked x ∧
    ∀ d, g d = none → e ≠ d → ∀ y, G.I y d → ¬G.Close x y := by
  have z := p.2 e ((agree px ix).symm.trans b) x ⟨ix,px⟩
  refine ⟨fun l => z.1 (h.leaf l),?_,?_⟩
  · rintro ⟨y,a,l⟩
    exact z.2.1 ⟨y,h.adj px a,h.leaf l⟩
  · intro d m ne y iy c
    obtain ⟨py,cy⟩ := h.close px c
    exact z.2.2 d ((agree py iy).symm.trans m) ne y ⟨iy,py⟩ cy

end Part

open Classical in
noncomputable def mix (A : E → Prop) (f g : Paint E) : Paint E :=
  fun e => if A e then f e else g e

variable {G} {N : Catalog V} {M : Catalog E} {f g : Paint E} {P : V → Prop}

theorem mix_cost (M : Catalog E) (A : E → Prop) (f g : Paint E) :
    M.cost (mix A f g) + M.cost (mix A g f) = M.cost f + M.cost g := by
  classical
  unfold Catalog.cost Catalog.blanks
  induction M.all with
  | nil => simp
  | cons e es ih =>
    by_cases i : A e <;> by_cases a : f e = none <;> by_cases b : g e = none <;>
      simp only [List.filter_cons,mix,i,a,b,decide_true,decide_false,
        if_true,if_false,Bool.false_eq_true,List.length_cons] at * <;> omega

theorem Part.combine (h : G.Part P) (M : Catalog E)
    (yes : h.net.Reserved M) (no : h.compl.net.Reserved M) : G.Reserved M := by
  classical
  intro f mf
  let A := G.Interior P
  let full : Paint E := fun _ => some Hue.X
  let u := mix A f full
  let v := mix A full f
  have pos : ∀ ⦃x e⦄, P x → G.I x e → A e := fun _ _ p i => h.fill i p
  have neg : ∀ ⦃x e⦄, ¬P x → G.I x e → ¬A e := fun _ _ q i => outer i q
  have pu : h.net.Proper u := by
    rintro x e d t ⟨i,p⟩ ⟨j,_⟩ a b
    exact @mf.1 x e d t i j (by simpa [u,mix,pos p i] using a) (by simpa [u,mix,pos p j] using b)
  have pv : h.compl.net.Proper v := by
    rintro x e d t ⟨i,p⟩ ⟨j,_⟩ a b
    exact @mf.1 x e d t i j (by simpa [v,mix,neg p i] using a) (by simpa [v,mix,neg p j] using b)
  obtain ⟨s,ps,cs,hs⟩ := yes.use pu
  obtain ⟨t,pt,ct,ht⟩ := no.use pv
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
  have small := mf.2 _ pg.1
  refine ⟨g,pg,by omega,?_⟩
  intro x e i leaf
  by_cases p : P x
  · exact (left p i).trans ((hs (by omega) ⟨i,p⟩ (h.leaf leaf)).trans (if_pos (pos p i)))
  · exact (right p i).trans ((ht (by omega) ⟨i,p⟩ (h.compl.leaf leaf)).trans (if_neg (neg p i)))

theorem Rooted.solve (test : CheckedTable) (N : Catalog V) (M : Catalog E)
    (h : G.Rooted) : G.Reserved M := by
  apply Classical.byContradiction
  intro bad
  let Bad := fun H : Net V E => H.Rooted ∧ ¬H.Reserved M
  obtain ⟨⟨H,all,fail⟩,best⟩ := minimize (fun H : {K // Bad K} => H.val.order N) ⟨G,h,bad⟩
  have ok : ∀ K : Net V E, K.Rooted → K.order N < H.order N → K.Reserved M := by
    intro K k lt
    exact Classical.byContradiction (fun no => Nat.not_le_of_lt lt (best ⟨K,k,no⟩))
  by_cases any : ∃ x, H.Live x
  · by_cases c : H.Connected
    · obtain ⟨x,l,_,leaf⟩ := all (fun _ => True) (fun _ _ _ _ => trivial)
        ⟨_,any.choose_spec,trivial⟩
      exact fail (prescribed_by_table test N M c (fun ex => ex.no_leaf c l leaf))
    apply c
    intro Q yes part x lx
    apply Classical.byContradiction
    intro nx
    have a : H.Part Q := part
    have lt := a.smaller N ⟨_,lx,nx⟩
    have lt' := a.compl.smaller N ⟨_,yes.choose_spec.1,fun h => h yes.choose_spec.2⟩
    exact fail (a.combine M (ok _ (a.rooted all) lt) (ok _ (a.compl.rooted all) lt'))
  · exact fail (fun f m => ⟨f,⟨m.1,fun e _ x ix => False.elim (any ⟨x,e,ix⟩)⟩,
      Nat.le_refl _,Pinned.refl _ _⟩)

#print axioms Rooted.solve
end Network.Net
