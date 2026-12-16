import MathlibPacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Bounding resistance by cycle rank

For a connected subcubic graph, three times the minimum number of
deletions needed for a proper three-edge-coloring is at most the number
of edges minus the number of vertices plus one. This includes Petersen
and Tietze. The final theorems use Mathlib's SimpleGraph and the same
resistance and line-graph distance as MathlibPacking.

The argument works directly with a finite padded incidence structure.
Split bridges and reduce triangles, then count vertices of degree three
around the alternating rings. A pentagon with a chord is treated in
place in the formal argument. This avoids intermediate multigraphs.
The equality classification in the paper is separate.
-/

/-! Counting vertices in a finite padded graph. We keep inactive labels so
both cutting a bridge and contracting a triangle preserve the types. -/

noncomputable section
open scoped Classical
open Finset
namespace Network.Net
variable {V E : Type} {G : Net V E} {x y z : V} {e d s : E}

theorem live_of_full (full : ¬G.Leaf x) : G.Live x := by
  by_contra h
  exact full (fun a _ i _ => False.elim (h ⟨a,i⟩))

theorem Adj.reverse (h : G.Adj x y) : G.Adj y x := by
  obtain ⟨a,j⟩ := h
  exact ⟨_,j.rev⟩

theorem Leaf.unique (h : G.Leaf x) (a : G.Adj x y) (b : G.Adj x z) : z = y := by
  obtain ⟨e,j⟩ := a
  obtain ⟨d,k⟩ := b
  obtain rfl := h _ _ j.left k.left
  exact j.unique k

theorem Adj.liveBoth (h : G.Adj x y) : G.Live x ∧ G.Live y := by
  obtain ⟨e,j⟩ := h
  exact ⟨⟨_,j.left⟩,⟨_,j.right⟩⟩

variable [Fintype V]

def cores (G : Net V E) := univ.filter fun x => ¬G.Leaf x
def tips (G : Net V E) := univ.filter fun x => G.Live x ∧ G.Leaf x
def solid (G : Net V E) := univ.filter fun x => ¬G.Leaf x ∧ ¬G.Marked x

@[simp] theorem mem_cores : x ∈ G.cores ↔ ¬G.Leaf x := by simp [cores]
@[simp] theorem mem_tips : x ∈ G.tips ↔ G.Live x ∧ G.Leaf x := by simp [tips]
@[simp] theorem mem_solid : x ∈ G.solid ↔ ¬G.Leaf x ∧ ¬G.Marked x := by simp [solid]

def Bound (G : Net V E) (M : Catalog E) :=
  ∀ {f}, G.Minimum M f → 6 * M.cost f + G.tips.card ≤ G.cores.card + 2

theorem Bound.use {M : Catalog E} (ok : G.Bound M) :
    ∃ f, G.Minimum M f ∧ 6 * M.cost f + G.tips.card ≤ G.cores.card + 2 := by
  obtain ⟨f,m⟩ := G.minimum M
  exact ⟨f,m,ok m⟩

end Network.Net
end

/-! Split along a bridge between two non-leaves, keeping a copy of
the bridge with a leaf end on each side. -/
noncomputable section
open scoped Classical
open Finset
namespace Network.Net
variable {V E : Type} {G : Net V E}

structure Cross (G : Net V E) where
  part : V → Prop
  x : V
  y : V
  e : E
  src : part x
  dst : ¬part y
  full : ¬G.Leaf x
  far : ¬G.Leaf y
  edge : G.Join x e y
  only : ∀ ⦃u v d⦄, G.I u d → G.I v d → part u → ¬part v → d = e

namespace Cross
variable (c : G.Cross) {x y z : V} {e d : E}

def rev : G.Cross where
  part := fun x => ¬c.part x
  x := c.y
  y := c.x
  e := c.e
  src := c.dst
  dst := not_not.mpr c.src
  full := c.far
  far := c.full
  edge := c.edge.rev
  only := fun _ _ _ i j p q => c.only j i (not_not.mp q) p

def left (e : E) := ∃ x, c.part x ∧ G.I x e

theorem keep : c.left c.e := ⟨_,c.src,c.edge.left⟩

theorem outer (m : ¬c.part x) (l : c.left e) (i : G.I x e) : e = c.e ∧ x = c.y := by
  obtain ⟨v,p,j⟩ := l
  obtain rfl := c.only j i p m
  exact ⟨rfl,(c.edge.all i).resolve_left fun h => m (h.symm ▸ c.src)⟩

def side : Net V E where
  I v a := G.I v a ∧ c.left a
  ends := by
    rintro u a ⟨i,h⟩
    obtain ⟨v,n,j,all⟩ := G.ends i
    exact ⟨v,n,⟨j,h⟩,fun z k => all z k.1⟩
  simple := fun n i j k l => G.simple n i.1 j.1 k.1 l.1
  cubic := by
    rintro u a b ⟨i,h⟩ ⟨j,k⟩ n
    have inP : c.part u := by
      by_contra out
      exact n ((c.outer out h i).1.trans (c.outer out k j).1.symm)
    obtain ⟨t,it,at',bt,all⟩ := G.cubic i j n
    exact ⟨t,⟨it,u,inP,it⟩,at',bt,fun d id => all d id.1⟩

theorem inc (m : c.part x) (i : G.I x e) : c.side.I x e := ⟨i,x,m,i⟩

theorem join (j : G.Join x e y) (m : c.part x) : c.side.Join x e y :=
  ⟨c.inc m j.left,⟨j.right,x,m,j.left⟩,j.ne⟩

theorem leaf (out : ¬c.part x) : c.side.Leaf x :=
  fun _ _ i j => (c.outer out i.2 i.1).1.trans (c.outer out j.2 j.1).1.symm

theorem connected (conn : G.Connected) : c.side.Connected := by
  intro P start step u live
  have reach : ∀ z, G.Live z → P (if c.part z then z else c.y) := by
    apply conn
    · obtain ⟨v,⟨a,i,l⟩,p⟩ := start
      refine ⟨v,⟨a,i⟩,?_⟩
      split
      · exact p
      next n => exact (c.outer n l i).2 ▸ p
    rintro s t ⟨d,j⟩ ps
    by_cases mem : c.part s
    · rw [if_pos mem] at ps
      have w := step ⟨d,c.join j mem⟩ ps
      by_cases pt : c.part t
      · rwa [if_pos pt]
      rw [if_neg pt]
      exact (c.outer pt ⟨s,mem,j.left⟩ j.right).2 ▸ w
    rw [if_neg mem] at ps
    by_cases pt : c.part t
    · rw [if_pos pt]
      exact step ⟨d,(c.join j.rev pt).rev⟩ ((c.outer mem ⟨t,pt,j.right⟩ j.left).2.symm ▸ ps)
    rwa [if_neg pt]
  obtain ⟨a,i,l⟩ := live
  by_cases mem : c.part u
  · simpa only [if_pos mem] using reach u ⟨_,i⟩
  have q := reach u ⟨_,i⟩
  rw [if_neg mem] at q
  exact (c.outer mem l i).2.symm ▸ q

variable [Fintype V]

theorem counts : c.side.cores = G.cores.filter c.part ∧
    c.side.tips = insert c.y (G.tips.filter c.part) := by
  constructor
  · ext v
    rw [mem_cores,mem_filter,mem_cores]
    exact ⟨fun n => ⟨fun l => n (fun _ _ i j => l _ _ i.1 j.1),
       Classical.byContradiction fun z => n (c.leaf z)⟩,
      fun ⟨n,p⟩ l => n (fun _ _ i j => l _ _ (c.inc p i) (c.inc p j))⟩
  · ext v
    rw [mem_tips,mem_insert,mem_filter,mem_tips]
    constructor
    · rintro ⟨⟨d,i,l⟩,f⟩
      by_cases p : c.part v
      · exact .inr ⟨⟨⟨_,i⟩,fun _ _ j k => f _ _ (c.inc p j) (c.inc p k)⟩,p⟩
      exact .inl (c.outer p l i).2
    rintro (rfl|⟨⟨⟨_,i⟩,f⟩,p⟩)
    · exact ⟨⟨_,c.edge.right,c.keep⟩,c.leaf c.dst⟩
    exact ⟨⟨_,c.inc p i⟩,fun _ _ j k => f _ _ j.1 k.1⟩

theorem fewer : c.side.cores.card < G.cores.card := by
  rw [c.counts.1]
  exact card_lt_card ⟨filter_subset _ _,fun h => c.dst (mem_filter.mp (h (mem_cores.mpr c.far))).2⟩

theorem totals :
    c.side.cores.card + c.rev.side.cores.card = G.cores.card ∧
    c.side.tips.card + c.rev.side.tips.card = G.tips.card + 2 := by
  rw [c.counts.1,c.rev.counts.1,c.counts.2,c.rev.counts.2,
    card_insert_of_notMem (by simp [c.dst]),
    card_insert_of_notMem (by simp [c.rev.dst])]
  have splitCount (s : Finset V) :
      (s.filter c.part).card + (s.filter c.rev.part).card = s.card :=
    @filter_card_add_filter_neg_card_eq_card V s c.part _
      (fun x => Classical.propDecidable (c.rev.part x))
  exact ⟨splitCount _,by
    have h : (G.tips.filter c.part).card +
        (G.tips.filter c.rev.part).card = G.tips.card :=
      splitCount _
    omega⟩

omit [Fintype V] in
theorem combine (M : Catalog E) {f g : Paint E}
    (fmin : c.side.Minimum M f) (gmin : c.rev.side.Minimum M g) :
    ∃ h, G.Proper h ∧ M.cost h ≤ M.cost f + M.cost g := by
  have ordinary (l : G.Cross) {u} (m : l.side.Minimum M u) : ∃ a, u l.e = some a := by
    cases h : u l.e with
    | some a => exact ⟨a,rfl⟩
    | none =>
      exact False.elim (m.state.not_leaf h ⟨l.edge.right,l.keep⟩ (l.leaf l.dst))
  obtain ⟨a,fa⟩ := ordinary c fmin
  obtain ⟨b,gb⟩ := ordinary c.rev gmin
  change g c.e = some b at gb
  let h := fun d => if c.left d then f d else (g d).map (Hue.swap b a)
  have pos : ∀ ⦃v d⦄, c.part v → G.I v d → h d = f d :=
    fun v _ p i => if_pos (show c.left _ from ⟨v,p,i⟩)
  have neg : ∀ ⦃v d⦄, ¬c.part v → G.I v d → h d = (g d).map (Hue.swap b a) := by
    intro v d p i
    unfold h
    split
    next l =>
      rw [(c.outer p l i).1,fa,gb]
      simp
    · rfl
  refine ⟨h,?_,?_⟩
  · intro v d t z i j hd ht
    by_cases p : c.part v
    · rw [pos p i] at hd
      rw [pos p j] at ht
      exact fmin.1 (c.inc p i) (c.inc p j) hd ht
    rw [neg p i] at hd
    rw [neg p j] at ht
    obtain ⟨u,hu,eu⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨w,hw,ew⟩ := Option.map_eq_some_iff.mp ht
    have eq := Hue.swap_inj b a (eu.trans ew.symm)
    exact gmin.1 (c.rev.inc p i) (c.rev.inc p j) hu (eq.symm ▸ hw)
  have sub : M.blanks h ⊆ M.blanks f ++ M.blanks g := by
    intro d m
    have hd := M.blank.mp m
    simp only [List.mem_append,Catalog.blank]
    unfold h at hd
    split at hd
    · exact Or.inl hd
    exact Or.inr (by simpa using hd)
  simpa only [List.length_append, Catalog.cost] using (Lists.size (M.nodup_blanks h) sub).1

theorem bound {M : Catalog E} (u : c.side.Bound M)
    (v : c.rev.side.Bound M) : G.Bound M := by
  intro q m
  obtain ⟨f,mf,hf⟩ := u.use
  obtain ⟨g,mg,hg⟩ := v.use
  obtain ⟨h,p,le⟩ := c.combine M mf mg
  have := (m.2 h p).trans le
  obtain ⟨h₁,h₂⟩ := c.totals
  omega

end Cross
end Network.Net
end

/-! A triangle with three distinct external neighbors can be reduced.
The color on the opposite attachment sets each internal edge. -/
noncomputable section
open scoped Classical
open Finset
namespace Network.Net
open Hue
variable {V E : Type} {G : Net V E}
  {f : Paint E} {x : V} {e d s : E}

theorem Star.colors (t : G.Star x e d s) {M : Catalog E} (p : G.Minimum M f) :
    ∃ a b c, Tri a b c ∧ Allows (f e) a ∧ Allows (f d) b ∧ Allows (f s) c := by
  cases he : f e with
  | none =>
    obtain ⟨b,hb⟩ := p.state.no_other t.l t.m he t.lm
    obtain ⟨c,hc⟩ := p.state.no_other t.l t.r he t.lr
    have h := complete (p.1.diff t.m t.r t.mr hb hc)
    exact ⟨_,b,c,h.rotate.rotate,.inr rfl,.inl hb,.inl hc⟩
  | some a =>
    cases hd : f d with
    | none =>
      obtain ⟨c,hc⟩ := p.state.no_other t.m t.r hd t.mr
      have h := complete (p.1.diff t.l t.r t.lr he hc)
      exact ⟨a,_,c,h.flip,.inl rfl,.inr rfl,.inl hc⟩
    | some b =>
      have h := p.1.diff t.l t.m t.lm he hd
      cases hs : f s with
      | none => exact ⟨a,b,_,complete h,.inl rfl,.inl rfl,.inr rfl⟩
      | some c =>
        exact ⟨a,b,c,⟨h,p.1.diff t.l t.r t.lr he hs,p.1.diff t.m t.r t.mr hd hs⟩,
          .inl rfl,.inl rfl,.inl rfl⟩

namespace Triangle
variable (T : G.Triangle)

theorem raise_minimum (M : Catalog E) (p : T.reduced.Minimum M f) :
    ∃ g, G.Proper g ∧ M.cost g ≤ M.cost f := by
  obtain ⟨a,b,c,tri,ha,hb,hc⟩ := T.tripod.star.colors p
  let g := fun e => if G.Interior T.region e then
    some (if e = T.a then a else if e = T.b then b else c) else f e
  have keep : ∀ ⦃e⦄, ¬G.Interior T.region e → g e = f e := fun _ h => if_neg h
  have ga : g T.a = some a := by simp [g,T.intA]
  have gb : g T.b = some b := by simp [g,T.intB,T.zs.lm.symm]
  have gc : g T.c = some c := by simp [g,T.intC,T.xs.lm.symm,T.ys.lm]
  have filled : ∀ ⦃e⦄, G.Interior T.region e → g e ≠ none := by
    intro e h
    simp [g,h]
  have P : G.Patch T.region f g 0 := by
    refine ⟨keep,?_,⟨[],Nat.le_refl _,fun _ h m => False.elim (filled h m)⟩,
      fun _ h m => False.elim (filled h m),fun _ _ h m => False.elim (filled h m)⟩
    rintro v (rfl|rfl|rfl)
    · exact T.xs.allow gb gc ((keep T.outP).symm ▸ ha) tri.rotate
    · exact T.ys.allow gc ga ((keep T.outQ).symm ▸ hb) tri.rotate.rotate
    · exact T.zs.allow ga gb ((keep T.outR).symm ▸ hc) tri
  exact ⟨g,P.proper_all (T.fan.outside_proper p.1),P.increase M⟩

variable [Fintype V]
theorem fewer : T.reduced.cores.card < G.cores.card := by
  apply card_lt_card
  refine ⟨?_,fun h => mem_cores.mp (h (mem_cores.mpr T.ys.not_leaf))
    (T.fan.pendant T.yR T.xy.ne.symm)⟩
  intro x m
  rw [mem_cores] at m ⊢
  intro leaf
  exact m (T.fan.leaf (T.leaf_out leaf) leaf)

theorem tips_le : G.tips.card ≤ T.reduced.tips.card := by
  apply card_le_card
  intro x h
  obtain ⟨⟨e,i⟩,leaf⟩ := mem_tips.mp h
  have o := T.leaf_out leaf
  exact mem_tips.mpr ⟨⟨e,(T.fan.outside o).mpr i⟩,T.fan.leaf o leaf⟩

theorem bound {M : Catalog E} (h : T.reduced.Bound M) : G.Bound M := by
  intro f mf
  obtain ⟨g,mg,u⟩ := h.use
  obtain ⟨p,hp,v⟩ := T.raise_minimum M mg
  have := (mf.2 p hp).trans v
  have := T.fewer
  have := T.tips_le
  omega

end Triangle
end Network.Net
end

/-! Among all optimal colorings, maximize the number of alternating
cycles containing a mark. This prevents two neighboring spokes from
both ending at marked vertices outside the cycles of an unmarked ring. -/
noncomputable section
open scoped Classical
open Finset
namespace Network.Net.Family
variable {V E C : Type} {G : Net V E} {S T : G.State C} {A : Family S} {B : Family T}
  {k l : C} {x y z w : V} {e : E} {a : Hue}

theorem mark_of_on (onX : (A.ring k).On x) (m : G.Marked x) : A.Mark k x := by
  obtain ⟨z,⟨d,j⟩,leaf⟩ := m
  exact ⟨z,⟨onX,d,j,fun h => (A.ring k).on_not_leaf
    ((A.ring k).has_on h j.right) leaf⟩,leaf⟩

theorem Mark.real (m : A.Mark k x) : G.Marked x := by
  obtain ⟨z,h,l⟩ := m
  exact ⟨z,h.adj,l⟩

theorem restricted_of_marked (u : (A.ring k).Arm x z) (out : A.Outside z)
    (m : G.Marked z) : ∃ e a, A.Restricted z e a k x := by
  obtain ⟨w,⟨e,j⟩,leaf⟩ := m
  have p : G.Pendant z e := ⟨w,j,leaf⟩
  obtain ⟨a,h⟩ := p.ordinary S
  exact ⟨e,a,p,out,h,u⟩

theorem Restricted.change (r : A.Restricted z e a k x) (s : (A.ring k).Side x y) :
    ∃ (T : G.State C) (B : Family T),
      A.Turn B k x y a ∧ ∀ l, l ≠ k → A.Stable B l := by
  obtain ⟨u,j,leaf⟩ := r.root.tip
  obtain ⟨U,pu,gap,mx,my,_⟩ := A.initial.at_edge k s (Hue.complete r.diff)
  have cl := r.path j leaf pu mx
  obtain ⟨B,fixed⟩ := pu.changed cl
  have off : ¬(y = x ∨ y = z ∨ y = u) := by
    rintro (h|h|h)
    · exact s.ne h.symm
    · exact r.out k (h ▸ s.onR)
    · exact A.leaf_out leaf k (h ▸ s.onR)
  refine ⟨_,B,pu.turn k (Hue.complete r.diff) gap mx my cl (.inl rfl) off B,?_⟩
  intro l n
  apply fixed
  rintro v hv (rfl|rfl|rfl)
  · exact n (A.owner hv s.onL)
  · exact r.out _ hv
  exact A.leaf_out leaf _ hv

variable [Fintype C]

def plainRings (A : Family S) :=
  univ.filter fun k => ∀ x, (A.ring k).On x → ¬G.Marked x

def Many (A : Family S) := ∀ (T : G.State C) (B : Family T), A.plainRings.card ≤ B.plainRings.card

theorem many (S : G.State C) : ∃ (T : G.State C) (B : Family T), B.Many := by
  obtain ⟨A⟩ := S.family
  let score : (Σ U : G.State C, Family U) → ℕ := fun p => p.2.plainRings.card
  obtain ⟨⟨T,B⟩,best⟩ := minimize score ⟨S,A⟩
  exact ⟨T,B,fun U D => best ⟨U,D⟩⟩

theorem Many.no_pair (best : A.Many) (plain : ∀ v, (A.ring k).On v → ¬G.Marked v)
    (s : (A.ring k).Side x y) (p : (A.ring k).Arm x z) (out : A.Outside z)
    (m : G.Marked z) (q : (A.ring k).Arm y w) (n : G.Marked w) : False := by
  obtain ⟨e,a,r⟩ := restricted_of_marked p out m
  obtain ⟨T,B,turn,fixed⟩ := r.change s
  have gained : k ∉ B.plainRings :=
    fun h => (mem_filter.mp h).2 w (turn.across _ q).onR n
  apply Nat.not_lt.mpr (best T B)
  apply card_lt_card
  refine ⟨?_,fun le => gained (le (mem_filter.mpr ⟨mem_univ _,plain⟩))⟩
  intro l hl
  have eq := (fixed l (fun h => gained (h ▸ hl))).1
  exact mem_filter.mpr ⟨mem_univ _,fun u h => (mem_filter.mp hl).2 u (by rw [eq]; exact h)⟩

end Network.Net.Family
end

/-! End effects after cutting bridges. The two degenerate connected
components are handled first. In the other pieces distinct live leaves
have distinct neighbors. -/
noncomputable section
open scoped Classical
open Finset
namespace Network.Net
variable {V E : Type} {G : Net V E}
    {x y z u v : V} {e d : E}

theorem star_of_full (n : ¬G.Leaf x) : ∃ a b c, G.Star x a b c := by
  by_contra h
  apply n
  intro a b i j
  by_contra ne
  obtain ⟨c,t⟩ := G.star i j ne
  exact h ⟨_,_,_,t⟩

theorem three_neighbors (s : Finset V) (h : ∀ y ∈ s, G.Adj x y) : s.card ≤ 3 := by
  by_cases lf : G.Leaf x
  · by_cases emp : s = ∅
    · simp [emp]
    obtain ⟨y,m⟩ := Finset.nonempty_iff_ne_empty.mpr emp
    have t : s ⊆ {y} := fun z p => mem_singleton.mpr (lf.unique (h _ m) (h _ p))
    have := card_le_card t
    rw [card_singleton] at this
    omega
  obtain ⟨a,b,c,t⟩ := star_of_full lf
  obtain ⟨r,j⟩ := G.other t.l
  obtain ⟨q,k⟩ := G.other t.m
  obtain ⟨p,l⟩ := G.other t.r
  apply (card_le_card (t := {r,q,p}) _).trans card_le_three
  intro z m
  obtain ⟨f,i⟩ := h _ m
  simp only [mem_insert,mem_singleton]
  rcases t.all _ i.left with rfl|rfl|rfl
  · exact .inl (j.unique i)
  · exact .inr (.inl (k.unique i))
  · exact .inr (.inr (l.unique i))

theorem isolated (h : G.Connected) (j : G.Join x e y) (a : G.Leaf x) (b : G.Leaf y) :
    ∀ z, G.Live z → z = x ∨ z = y := by
  apply h
  · exact ⟨x,⟨_,j.left⟩,.inl rfl⟩
  rintro s t u (rfl|rfl)
  · exact .inr (a.unique ⟨_,j⟩ u)
  · exact .inl (b.unique ⟨_,j.rev⟩ u)

theorem tip_neighbor (h : G.Connected) (core : ∃ x, ¬G.Leaf x)
    (lx : G.Leaf x) (j : G.Join x e y) : ¬G.Leaf y := by
  intro ly
  obtain ⟨u,full⟩ := core
  rcases isolated h j lx ly u (live_of_full full) with rfl|rfl
  · exact full lx
  · exact full ly

/-- A nonempty proper set of internal vertices needs at least two exits
to internal vertices, unless there is a bridge. -/
theorem no_exit (h : G.Connected) (free : G.Cross → False)
    (P : V → Prop) (start : P x) (left : ¬G.Leaf x) (out : ¬P y) (right : ¬G.Leaf y)
    (atMost : ∀ ⦃u v w z a b⦄, P u → ¬P v → ¬G.Leaf v → G.Join u a v →
      P w → ¬P z → ¬G.Leaf z → G.Join w b z → a = b)
    (inside : ∀ u, P u → ¬ G.Leaf u) : False := by
  let Q := fun s => P s ∨ G.Leaf s ∧ ∃ t, P t ∧ G.Adj s t
  have first : Q x := .inl start
  have last : ¬ Q y := fun p => right (p.resolve_left out).1
  have step : ∀ ⦃s t a⦄, G.Join s a t → Q s → ¬Q t → P s ∧ ¬P t ∧ ¬G.Leaf t := by
    intro s t a j m n
    have ps : P s := by
      rcases m with p | ⟨lf,w,p,k⟩
      · exact p
      exact False.elim (n (.inl ((lf.unique ⟨a,j⟩ k) ▸ p)))
    exact ⟨ps,fun p => n (.inl p),fun l => n (.inr ⟨l,s,ps,_,j.rev⟩)⟩
  have crossing : ∃ s t a, G.Join s a t ∧ Q s ∧ ¬Q t := by
    by_contra no
    apply last
    apply h Q ⟨x,live_of_full left,first⟩ _ y (live_of_full right)
    rintro s t ⟨a,j⟩ p
    exact Classical.byContradiction fun n => no ⟨s,t,a,j,p,n⟩
  obtain ⟨s,t,a,j,p,n⟩ := crossing
  obtain ⟨ps,nt,ft⟩ := step j p n
  apply free
  refine ⟨Q,s,t,a,p,n,inside _ ps,ft,j,?_⟩
  intro u v b i l m r
  have k : G.Join u b v := ⟨i,l,fun eq => r (eq ▸ m)⟩
  obtain ⟨pu,nv,fv⟩ := step k m r
  exact atMost pu nv fv k ps nt ft j

variable [Fintype V]

theorem small_bound (h : G.Connected) (M : Catalog E) (small : G.cores.card ≤ 1) :
    G.Bound M := by
  intro f m
  have cost : M.cost f = 0 := by
    by_contra n
    let k : Fin (M.cost f) := ⟨0,by omega⟩
    have hole := m.state.uncolored k
    obtain ⟨x,y,j⟩ := m.state.ends hole
    have sub : ({x,y} : Finset V) ⊆ G.cores := by
      simp only [insert_subset_iff,singleton_subset_iff,mem_cores]
      exact ⟨m.state.not_leaf hole j.left,m.state.not_leaf hole j.right⟩
    have := card_le_card sub
    rw [card_pair j.ne] at this
    omega
  rw [cost]
  by_cases core : ∃ x, ¬G.Leaf x
  · obtain ⟨x,full⟩ := core
    have pos : 0 < G.cores.card := card_pos.mpr ⟨x,mem_cores.mpr full⟩
    have n : G.tips.card ≤ 3 := by
      apply three_neighbors (G := G) (x := x)
      intro v i
      obtain ⟨⟨a,ia⟩,lv⟩ := mem_tips.mp i
      obtain ⟨z,j⟩ := G.other ia
      have nz := tip_neighbor h ⟨_,full⟩ lv j
      have eq : x = z := by
        apply Finset.card_le_one.mp small
        · exact mem_cores.mpr full
        · exact mem_cores.mpr nz
      exact eq.symm ▸ (show G.Adj z v from ⟨_,j.rev⟩)
    omega
  by_cases emp : G.tips = ∅
  · simp [emp]
  obtain ⟨x,p⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨⟨a,i⟩,l⟩ := mem_tips.mp p
  obtain ⟨y,j⟩ := G.other i
  have ly : G.Leaf y := Classical.byContradiction fun n => core ⟨_,n⟩
  have sub : G.tips ⊆ {x,y} := by
    intro v m
    simpa only [mem_insert,mem_singleton] using isolated h j l ly v (mem_tips.mp m).1
  have := card_le_card sub
  rw [card_pair j.ne] at this
  omega

structure Piece (G : Net V E) : Prop where
  conn : G.Connected
  big : 1 < G.cores.card
  free : G.Cross → False
  flat : G.Triangle → False

namespace Piece
variable (a : G.Piece)
include a

theorem other_full (x : V) : ∃ y, x ≠ y ∧ ¬G.Leaf y := by
  by_contra no
  apply (Nat.not_le.mpr a.big)
  have s : G.cores ⊆ {x} := by
    intro y p
    exact mem_singleton.mpr (Classical.byContradiction fun n =>
      no ⟨_,Ne.symm n,mem_cores.mp p⟩)
  exact (card_le_card s).trans (by simp)

theorem one_tip (n : ¬G.Leaf x) (i : G.Join x e y) (j : G.Join x d z)
    (ly : G.Leaf y) (lz : G.Leaf z) : y = z := by
  by_contra ne
  obtain ⟨u,xu,t⟩ := a.other_full x
  obtain ⟨f,h⟩ := G.star i.left j.left (by rintro rfl; exact ne (j.unique i))
  have only : ∀ {w b}, ¬G.Leaf w → G.Join x b w → b = f := by
    intro w b m k
    rcases h.all b k.left with rfl|rfl|rfl
    · exact False.elim (m (i.unique k ▸ ly))
    · exact False.elim (m (j.unique k ▸ lz))
    · rfl
  apply no_exit a.conn a.free (fun v => v = x) rfl n xu.symm t
  · rintro _ _ _ _ _ _ rfl _ p k rfl _ q l
    exact (only p k).trans (only q l).symm
  · rintro _ rfl
    exact n

theorem pay_tips : G.solid.card + G.tips.card ≤ G.cores.card := by
  obtain ⟨x,m⟩ := card_pos.mp (show 0 < G.cores.card from lt_trans Nat.zero_lt_one a.big)
  have core : ∃ x, ¬G.Leaf x := ⟨_,mem_cores.mp m⟩
  have choices : ∀ u ∈ G.tips, ∃ y, G.Adj u y ∧ ¬G.Leaf y := by
    intro u p
    obtain ⟨⟨e,i⟩,l⟩ := mem_tips.mp p
    obtain ⟨y,j⟩ := G.other i
    exact ⟨y,⟨_,j⟩,tip_neighbor a.conn core l j⟩
  let R := G.cores.filter G.Marked
  let f (v : V) := if h : v ∈ G.tips then (choices _ h).choose else v
  have ok : ∀ {v}, v ∈ G.tips → G.Adj v (f v) ∧ ¬G.Leaf (f v) := by
    intro v p
    rw [show f v = _ from dif_pos p]
    exact (choices v p).choose_spec
  have count : G.tips.card ≤ R.card := by
    apply card_le_card_of_injOn f
    · intro v p
      obtain ⟨j,h⟩ := ok p
      exact mem_filter.mpr ⟨mem_cores.mpr h,v,j.reverse,(mem_tips.mp p).2⟩
    intro u p v q eq
    obtain ⟨⟨e,i⟩,h⟩ := ok p
    obtain ⟨⟨d,j⟩,_⟩ := ok q
    rw [←eq] at j
    exact a.one_tip h i.rev j.rev (mem_tips.mp p).2 (mem_tips.mp q).2
  have rest : G.solid = G.cores.filter (fun x => ¬ G.Marked x) := by
    ext x
    simp
  rw [rest]
  have decomp := filter_card_add_filter_neg_card_eq_card (s := G.cores) G.Marked
  unfold R at count
  omega

end Piece

end Network.Net
end

/-! A solid vertex has three units. On a cycle, or adjacent to just
one cycle, all three are available. Shared off-cycle vertices give
one unit to each cycle they meet. -/
noncomputable section
open scoped Classical
open Finset
namespace Network.Net.Family
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S}
  {k l m : C} {x y z w u : V} {e d : E}

def Touch (A : Family S) (k : C) (x : V) := A.Outside x ∧ ∃ y, (A.ring k).Arm y x
def Sole (A : Family S) (k : C) (x : V) :=
  A.Touch k x ∧ ∀ l, A.Touch l x → k = l

def Sends (A : Family S) (k l : C) :=
  (A.ring k).n = 5 ∧ ∀ x, (A.ring k).On x → A.Direct k x l

section
variable [Fintype V]
def seats (A : Family S) (k : C) := G.solid.filter (A.ring k).On
def near (A : Family S) (k : C) := G.solid.filter (A.Touch k)
def solo (A : Family S) (k : C) := G.solid.filter (A.Sole k)
def pay (A : Family S) (k : C) :=
  3 * (A.seats k).card + (A.near k).card + 2 * (A.solo k).card

@[simp] theorem mem_seats : x ∈ A.seats k ↔ x ∈ G.solid ∧ (A.ring k).On x := mem_filter

theorem solo_near : A.solo k ⊆ A.near k := by
  intro x h
  obtain ⟨i,j⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨i,j.1⟩

theorem credit (A : Family S) (k : C) :
    3 * (A.seats k).card + 3 * (A.solo k).card ≤ A.pay k := by
  have := card_le_card (solo_near (A := A) (k := k))
  unfold pay
  omega
end

variable [Fintype C]

def demands (A : Family S) (k : C) := univ.filter fun l => A.Sends l k
def grant (A : Family S) (k : C) := univ.filter fun l => A.Sends k l

theorem transpose {I J : Type} [Fintype I] (s : Finset J) (p : I → J → Prop) :
    ∑ i, (s.filter (p i)).card = ∑ j ∈ s, (univ.filter fun i => p i j).card := by
  simp_rw [card_eq_sum_ones,sum_filter]
  rw [sum_comm]

theorem contacts (A : Family S) (x : V) :
    (univ.filter fun k => A.Touch k x).card ≤ 3 := by
  rw [←card_range 3]
  apply card_le_card_of_injOn (fun k => (A.hue k).rank)
  · exact fun k _ => mem_range.mpr (Nat.lt_succ_of_le (Hue.bound _))
  intro i hi j hj eq
  have same := Hue.inj eq
  obtain ⟨u,a⟩ := (mem_filter.mp hi).2.2
  obtain ⟨v,b⟩ := (mem_filter.mp hj).2.2
  by_cases n : u = v
  · subst v
    exact A.owner a.1 b.1
  · exact False.elim (A.diff_type a b n same)

theorem per_vertex (A : Family S) (x : V) :
    3 * (univ.filter fun k => (A.ring k).On x).card +
      (univ.filter fun k => A.Touch k x).card +
      2 * (univ.filter fun k => A.Sole k x).card ≤ 3 := by
  by_cases out : A.Outside x
  · have emp : (univ.filter fun k => (A.ring k).On x) = ∅ := by
      ext k
      simp [out k]
    rw [emp,card_empty]
    by_cases sol : ∃ k, A.Sole k x
    · obtain ⟨k,s⟩ := sol
      have sub : (univ.filter fun l => A.Touch l x) ⊆ {k} :=
        fun l m => mem_singleton.mpr (s.2 l (mem_filter.mp m).2).symm
      have sub' : (univ.filter fun l => A.Sole l x) ⊆ {k} :=
        fun l m => sub (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩)
      have h := card_le_card sub
      have i := card_le_card sub'
      rw [card_singleton] at h i
      omega
    have no : (univ.filter fun k => A.Sole k x) = ∅ := by
      ext k
      simp [show ¬A.Sole k x from fun h => sol ⟨_,h⟩]
    rw [no,card_empty]
    have := A.contacts x
    omega
  have sub : (univ.filter fun k => (A.ring k).On x).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact A.owner (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have n : ∀ k, ¬A.Touch k x := fun _ i => out i.1
  have m : ∀ k, ¬A.Sole k x := fun _ i => out i.1.1
  simp only [n,m,filter_false,card_empty]
  omega

variable [Fintype V]
def Balanced (A : Family S) (k : C) :=
  18 + 3 * (A.demands k).card ≤ A.pay k + 3 * (A.grant k).card

theorem total (A : Family S) : ∑ k, A.pay k ≤ 3 * G.solid.card := by
  have h := Finset.sum_le_sum (s := G.solid) (fun x _ => A.per_vertex x)
  simp only [pay,seats,near,solo,sum_add_distrib,← mul_sum]
  rw [transpose _ (fun k => (A.ring k).On),transpose _ A.Touch,transpose _ A.Sole]
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at h
  omega

theorem balance (A : Family S) (all : ∀ k, A.Balanced k) :
    6 * Fintype.card C ≤ G.solid.card := by
  have h := Finset.sum_le_sum (s := univ) (fun k _ => all k)
  have eq : ∑ k, (A.grant k).card = ∑ k, (A.demands k).card := transpose univ A.Sends
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,card_univ,eq] at h
  have := A.total
  omega

end Network.Net.Family
end

/-! Ring vertices, marks, positions next to marks, and positions
whose spokes leave the ring for a non-leaf. -/
noncomputable section
open scoped Classical
open Finset
namespace Network.Net.Family
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S}
  {k l m : C} {x y z w u : V} {e d : E}

theorem plain_of_sole (p : (A.ring k).On x) (n : ¬A.Mark k x) : ¬G.Marked x :=
  fun r => n (mark_of_on p r)

theorem direct_full (h : A.Direct k x l) : ¬G.Marked x := by
  have p : (A.ring k).On x := by obtain ⟨_,_,a,_⟩ := h; exact a.1
  exact plain_of_sole p (fun m => m.not_direct h)

variable [Fintype V]

def places (A : Family S) (k : C) := univ.filter (A.ring k).On
def flags (A : Family S) (k : C) := (A.places k).filter G.Marked
def flanks (A : Family S) (k : C) :=
  univ.filter fun x => ∃ y, A.Mark k y ∧ (A.ring k).Side y x
def exits (A : Family S) (k : C) :=
  univ.filter fun x => ∃ z, (A.ring k).Arm x z ∧ ¬(A.ring k).On z ∧ ¬G.Leaf z

@[simp] theorem mem_places : x ∈ A.places k ↔ (A.ring k).On x := by simp [places]
@[simp] theorem mem_flags : x ∈ A.flags k ↔ A.Mark k x := by
  simp only [flags,mem_filter,mem_places]
  exact ⟨fun ⟨p,m⟩ => mark_of_on p m,fun h => ⟨by obtain ⟨_,a,_⟩ := h; exact a.1,h.real⟩⟩

theorem card_places (A : Family S) (k : C) : (A.places k).card = (A.ring k).n := by
  let R := A.ring k
  have h : A.places k = univ.image R.v := by
    ext x
    simp [R,Ring.On]
  rw [h,card_image_of_injective _ R.inj,card_univ,Fintype.card_fin]

theorem part (A : Family S) (k : C) :
    (A.flags k).card + (A.seats k).card = (A.ring k).n := by
  have rest : A.seats k = (A.places k).filter fun x => ¬G.Marked x := by
    ext x
    simp only [mem_seats,mem_solid,mem_filter,mem_places]
    exact ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨(A.ring k).on_not_leaf p.1,p.2⟩,p.1⟩⟩
  rw [rest,← A.card_places k]
  exact filter_card_add_filter_neg_card_eq_card G.Marked

theorem exits_sub : A.exits k ⊆ A.seats k := by
  intro x p
  obtain ⟨z,arm,_,nz⟩ := (mem_filter.mp p).2
  refine mem_seats.mpr ⟨mem_solid.mpr ⟨arm.not_leaf,?_⟩,arm.1⟩
  intro m
  obtain ⟨v,g,l⟩ := mark_of_on arm.1 m
  exact nz (g.unique arm ▸ l)

theorem flanks_sub : A.flanks k ⊆ A.seats k := by
  intro x p
  obtain ⟨y,m,s⟩ := (mem_filter.mp p).2
  exact mem_seats.mpr ⟨mem_solid.mpr ⟨(A.ring k).on_not_leaf s.onR,
    plain_of_sole s.onR (m.no_mark s)⟩,s.onR⟩

theorem around (A : Family S) (k : C) :
    2 * (A.flags k).card ≤ (A.flanks k).card := by
  let R := A.ring k
  let f := fun x => univ.filter (R.Side x)
  have dis : (↑(A.flags k) : Set V).PairwiseDisjoint f := by
    intro x mx y my n
    apply disjoint_left.mpr
    intro z p q
    exact (mem_flags.mp mx).no_two
      ⟨n,z,(mem_filter.mp p).2,((mem_filter.mp q).2).rev⟩ (mem_flags.mp my)
  have sub : (A.flags k).biUnion f ⊆ A.flanks k := by
    intro z p
    obtain ⟨x,m,u⟩ := mem_biUnion.mp p
    exact mem_filter.mpr ⟨mem_univ _,x,mem_flags.mp m,(mem_filter.mp u).2⟩
  have h := card_le_card sub
  rw [card_biUnion dis] at h
  have le : ∑ _x ∈ A.flags k, 2 ≤ ∑ x ∈ A.flags k, (f x).card := by
    apply sum_le_sum
    intro x p
    obtain ⟨i,rfl⟩ := mem_places.mp (mem_filter.mp p).1
    have n : R.v (R.prev i) ≠ R.v (R.next i) := by
      intro eq
      exact R.nx2 i (by rw [←R.inj eq]; simp)
    have sub : ({R.v (R.prev i),R.v (R.next i)} : Finset V) ⊆ f (R.v i) := by
      simp only [f,insert_subset_iff,singleton_subset_iff,mem_filter,mem_univ,true_and]
      exact ⟨by simpa using (R.side (R.prev i)).rev,R.side i⟩
    simpa only [card_pair n] using card_le_card sub
  rw [sum_const,nsmul_eq_mul,Nat.mul_comm] at le
  exact le.trans h

theorem spaces (A : Family S) (k : C) :
    2 * (A.flags k).card ≤ (A.seats k).card :=
  (A.around k).trans (card_le_card flanks_sub)

theorem two_exits [Fintype C] (piece : G.Piece) (n : 1 < Fintype.card C) (k : C) :
    2 ≤ (A.exits k).card := by
  by_contra h
  have small : (A.exits k).card ≤ 1 := by omega
  have diff : ∃ j, j ≠ k := by
    by_contra no
    have sub : (univ : Finset C) ⊆ {k} :=
      fun x _ => mem_singleton.mpr (Classical.byContradiction fun ne => no ⟨x,ne⟩)
    have t := card_le_card sub
    rw [card_univ,card_singleton] at t
    omega
  obtain ⟨l,ne⟩ := diff
  let R := A.ring k
  let x := R.v R.first
  let y := (A.ring l).v (A.ring l).first
  have kx : R.On x := ⟨_,rfl⟩
  have ly : (A.ring l).On y := ⟨_,rfl⟩
  apply no_exit piece.conn piece.free R.On kx (R.on_not_leaf kx)
    (fun hy => ne (A.owner ly hy)) ((A.ring l).on_not_leaf ly) _ (fun _ h => R.on_not_leaf h)
  intro u v w z a b pu nv fv i pw nz fz j
  have uv : R.Arm u v := ⟨pu,a,i,fun h => nv (R.has_on h i.right)⟩
  have wz : R.Arm w z := ⟨pw,b,j,fun h => nz (R.has_on h j.right)⟩
  have eu : u ∈ A.exits k := mem_filter.mpr ⟨mem_univ _,_,uv,nv,fv⟩
  have ew : w ∈ A.exits k := mem_filter.mpr ⟨mem_univ _,_,wz,nz,fz⟩
  have eq : u = w := card_le_one.mp small _ eu _ ew
  subst w
  have r := uv.unique wz
  subst v
  exact i.same j

end Network.Net.Family
end

/-! A pentagon sending five links to one other ring needs one unit
of vertex count from that ring. All such claims are disjoint. -/
noncomputable section
open scoped Classical
open Finset
namespace Network.Net.Family
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S}
  {k l m : C} {x y z w u : V} {e d : E}

theorem Sends.ne (h : A.Sends l k) : l ≠ k :=
  (h.2 _ ⟨(A.ring l).first,rfl⟩).1

theorem Sends.closed (h : A.Sends l k) (i : (A.ring l).On x) (j : G.Adj x y) :
    (A.ring l).On y ∨ (A.ring k).On y := by
  obtain ⟨e,m⟩ := j
  by_cases p : (A.ring l).Has e
  · exact .inl ((A.ring l).has_on p m.right)
  obtain ⟨_,v,g,t⟩ := h.2 x i
  exact .inr (g.unique (show (A.ring l).Arm x y from ⟨i,e,m,p⟩) ▸ t)

variable [Fintype V]
def linkedTo (A : Family S) (k l : C) := (A.seats k).filter fun x => A.Direct k x l

theorem Sends.five (h : A.Sends l k) : 5 ≤ (A.linkedTo k l).card := by
  let R := A.ring l
  have sub : univ.image R.out ⊆ A.linkedTo k l := by
    intro y p
    obtain ⟨i,_,rfl⟩ := mem_image.mp p
    have m := h.2 _ (R.arm i).1
    have iy : (A.ring k).On (R.out i) := by
      obtain ⟨_,u,t,v⟩ := m
      exact t.unique (R.arm i) ▸ v
    have rev : A.Direct k (R.out i) l :=
      ⟨h.ne.symm,_,A.other_arm (R.arm i) iy,(R.arm i).1⟩
    exact mem_filter.mpr ⟨mem_seats.mpr
      ⟨mem_solid.mpr ⟨(A.ring k).on_not_leaf iy,direct_full rev⟩,iy⟩,rev⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ (A.out_inj l),card_univ,Fintype.card_fin] at le
  exact h.1 ▸ le

theorem Sends.reverse (h : A.Sends l k) (eq : (A.ring k).n = 5) : A.Sends k l := by
  have sub : A.linkedTo k l ⊆ A.places k :=
    fun _ p => mem_places.mpr (mem_seats.mp (mem_filter.mp p).1).2
  have same := eq_of_subset_of_card_le sub (by rw [card_places,eq]; exact h.five)
  exact ⟨eq,fun x i => (mem_filter.mp (same.symm ▸ mem_places.mpr i : x ∈ A.linkedTo k l)).2⟩

variable [Fintype C]

theorem Sends.all (h : A.Sends l k) (eq : (A.ring k).n = 5) (conn : G.Connected) :
    6 * Fintype.card C ≤ G.solid.card + 2 := by
  have g := h.reverse eq
  let P := fun x => (A.ring l).On x ∨ (A.ring k).On x
  have reach : ∀ x, G.Live x → P x := by
    apply conn
    · exact ⟨_,⟨_,((A.ring l).join (A.ring l).first).left⟩,.inl ⟨_,rfl⟩⟩
    rintro x y j (i|i)
    · exact h.closed i j
    exact (g.closed i j).symm
  have sub : (univ : Finset C) ⊆ {l,k} := by
    intro m _
    have i := ((A.ring m).arm (A.ring m).first).1
    have t := reach _ (live_of_full ((A.ring m).on_not_leaf i))
    simp only [mem_insert,mem_singleton]
    exact t.imp (A.owner i) (A.owner i)
  have count := card_le_card sub
  rw [card_univ,card_pair h.ne] at count
  have dis : Disjoint (A.seats l) (A.seats k) :=
    disjoint_left.mpr (fun _ i j => h.ne (A.owner (mem_seats.mp i).2 (mem_seats.mp j).2))
  have le : A.seats l ∪ A.seats k ⊆ G.solid :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have len := card_le_card le
  rw [card_union_of_disjoint dis] at len
  have a := h.five.trans (card_le_card (show A.linkedTo k l ⊆ A.seats k from filter_subset _ _))
  have b := g.five.trans (card_le_card (show A.linkedTo l k ⊆ A.seats l from filter_subset _ _))
  omega

theorem received (A : Family S) (k : C) :
    5 * (A.demands k).card + 2 * (A.flags k).card ≤ (A.seats k).card := by
  let F := A.linkedTo k
  let D := A.demands k
  have sep : (↑D : Set C).PairwiseDisjoint F := by
    intro i _ j _ n
    apply disjoint_left.mpr
    intro x p q
    exact n ((mem_filter.mp p).2.unique (mem_filter.mp q).2)
  have avoid : Disjoint (D.biUnion F) (A.flanks k) := by
    apply disjoint_left.mpr
    intro x p q
    obtain ⟨l,_,e⟩ := mem_biUnion.mp p
    obtain ⟨_,m,s⟩ := (mem_filter.mp q).2
    exact m.no_direct s (mem_filter.mp e).2
  have sub : D.biUnion F ∪ A.flanks k ⊆ A.seats k := by
    apply union_subset _ flanks_sub
    intro x p
    obtain ⟨l,_,e⟩ := mem_biUnion.mp p
    exact (mem_filter.mp e).1
  have c := card_le_card sub
  rw [card_union_of_disjoint avoid,card_biUnion sep] at c
  have low : ∑ _i ∈ D, 5 ≤ ∑ i ∈ D, (F i).card :=
    sum_le_sum (fun _ m => (mem_filter.mp m).2.five)
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at low
  exact (Nat.add_le_add low (A.around k)).trans c

theorem large_ring (A : Family S) (k : C) (long : 7 ≤ (A.ring k).n)
    (extra : (A.ring k).n = 7 → (A.flags k).card = 2 → 0 < (A.solo k).card) :
    A.Balanced k := by
  have h := A.received k
  have t := A.part k
  have i := A.credit k
  have j := A.spaces k
  obtain ⟨p,len⟩ := (A.ring k).odd
  unfold Balanced
  by_cases b : (A.ring k).n = 7 ∧ (A.flags k).card = 2
  · have := extra b.1 b.2
    omega
  omega

end Network.Net.Family
end

/-! Vertices next to marks and links can receive full credit for
their external spokes. -/
noncomputable section
open scoped Classical
open Finset
namespace Network.Net.Family
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S}
  {k l m : C} {x y z w u : V} {e d : E}

def Anchor (A : Family S) (k : C) (x : V) :=
  A.Mark k x ∨ ∃ l, A.Direct k x l

theorem outward (g : (A.ring k).Arm x z) (off : ¬(A.ring k).On z)
    (free : ∀ l, ¬A.Direct k x l) : A.Outside z := by
  intro l i
  by_cases n : k = l
  · subst l
    exact off i
  exact free _ ⟨n,z,g,i⟩

variable [Fintype V]

omit [Fintype V] in
theorem count_endpoints (D W : Finset V)
    (arms : ∀ x ∈ D, ∃ z, (A.ring k).Arm x z ∧ z ∈ W) : D.card ≤ W.card := by
  let f (x : V) := if m : x ∈ D then (arms _ m).choose else x
  have ok : ∀ {x}, x ∈ D → (A.ring k).Arm x (f x) ∧ f x ∈ W := by
    intro x m
    rw [show f x = _ from dif_pos m]
    exact (arms _ m).choose_spec
  apply card_le_card_of_injOn f (fun _ m => (ok m).2)
  intro x i y j eq
  exact A.unique_source (ok i).1 (eq.symm ▸ (ok j).1)

theorem solo_exit (p : x ∈ A.exits k) (free : ∀ l, ¬A.Direct k x l)
    (s : (A.ring k).Side x y) (h : A.Anchor k y) :
    ∃ z, (A.ring k).Arm x z ∧ z ∈ A.solo k := by
  obtain ⟨z,g,off,nz⟩ := (mem_filter.mp p).2
  have o := outward g off free
  have n : ¬G.Marked z := by
    intro m
    obtain ⟨_,_,r⟩ := restricted_of_marked g o m
    obtain ⟨p,q⟩ := r.plain s
    rcases h with i|⟨l,j⟩
    · exact p i
    exact q l j
  refine ⟨z,g,mem_filter.mpr ⟨mem_solid.mpr ⟨nz,n⟩,⟨o,x,g⟩,?_⟩⟩
  rintro l ⟨_,u,f⟩
  by_cases eq : x = u
  · subst u
    exact A.owner g.1 f.1
  have sh : A.Shared k x l := ⟨z,u,g,f,eq⟩
  rcases h with m|⟨j,d⟩
  · exact False.elim (m.no_shared s.rev sh)
  · exact False.elim (d.no_shared s.rev sh)

theorem flank_bound (A : Family S) (k : C) :
    (A.flanks k).card + (A.exits k).card ≤ (A.seats k).card + (A.solo k).card := by
  have sub : A.flanks k ∪ A.exits k ⊆ A.seats k := union_subset flanks_sub exits_sub
  have pay : (A.flanks k ∩ A.exits k).card ≤ (A.solo k).card := by
    apply count_endpoints (A := A) (k := k)
    intro x i
    obtain ⟨f,p⟩ := mem_inter.mp i
    obtain ⟨y,m,s⟩ := (mem_filter.mp f).2
    exact solo_exit p (fun _ => m.no_direct s) s.rev (.inl m)
  rw [← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card sub) pay

theorem heptagon [Fintype C] (piece : G.Piece) (mult : 1 < Fintype.card C)
    (n : (A.ring k).n = 7) (a : (A.flags k).card = 2) : 0 < (A.solo k).card := by
  have := A.around k
  have := A.part k
  have := A.flank_bound k
  have := two_exits (A := A) piece mult k
  omega

theorem Many.free_count [Fintype C] (opt : A.Many) (n : (A.ring k).n = 5)
    (plain : ∀ x, (A.ring k).On x → ¬G.Marked x)
    (ex : A.seats k ⊆ A.exits k) (free : ∀ x l, ¬A.Direct k x l) :
    3 ≤ (A.near k).card := by
  let R := A.ring k
  let p := fun i => ¬G.Marked (R.out i)
  let F := univ.filter p
  have ext : ∀ i, A.Outside (R.out i) ∧ ¬G.Leaf (R.out i) := by
    intro i
    have m := (R.arm i).1
    obtain ⟨z,g,u,t⟩ := (mem_filter.mp
      (ex (mem_seats.mpr ⟨mem_solid.mpr ⟨R.on_not_leaf m,plain _ m⟩,m⟩))).2
    rw [(R.arm i).unique g]
    exact ⟨outward g u (free _),t⟩
  have low : (univ.filter (fun i => ¬p i)).card ≤ F.card := by
    apply card_le_card_of_injOn R.next
    · intro i j
      have m : G.Marked (R.out i) := not_not.mp (mem_filter.mp j).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      exact fun g => opt.no_pair plain (R.side i) (R.arm i) (ext i).1 m (R.arm _) g
    intro i _ j _ h
    simpa using congrArg R.prev h
  have bound : F.card ≤ (A.near k).card := by
    apply card_le_card_of_injOn R.out
    · intro i j
      exact mem_filter.mpr ⟨mem_solid.mpr ⟨(ext i).2,(mem_filter.mp j).2⟩,
        (ext i).1,_,R.arm i⟩
    exact (A.out_inj k).injOn
  have count := filter_card_add_filter_neg_card_eq_card (s := univ) p
  rw [card_univ,Fintype.card_fin] at count
  change F.card + _ = (A.ring k).n at count
  omega

end Network.Net.Family
end

/-! For the numerical inequality we can leave diamonds uncontracted.
A chord of an alternating pentagon forms a triangle. If that triangle
does not contract, four spokes are internal and the entire piece can
have only one alternating cycle. -/
noncomputable section
open scoped Classical
open Finset
namespace Network.Net.Family
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S}
  {k l m : C} {x y z w u : V} {e d : E}

theorem five_cases (w : Wheel) (h : w.n = 5) (i j : w.Pos) :
    i = j ∨ w.next i = j ∨ w.next j = i ∨
      w.next (w.next i) = j ∨ w.next (w.next j) = i := by
  have := i.isLt
  have := j.isLt
  simp only [Fin.ext_iff,Wheel.next_val]
  split_ifs <;> omega

variable [Fintype V]

theorem chord_flags (piece : G.Piece) (n : (A.ring k).n = 5)
    (i : (A.ring k).Pos)
    (a : (A.ring k).Arm ((A.ring k).v i) ((A.ring k).v ((A.ring k).next ((A.ring k).next i)))) :
    (A.ring k).On ((A.ring k).out ((A.ring k).next i)) := by
  let R := A.ring k
  let j := R.next i
  let p := R.next j
  let x := R.v i
  let y := R.v j
  let z := R.v p
  let v := R.out j
  let u := R.v (R.prev i)
  let w := R.v (R.next p)
  have chord : G.Join x (R.spoke i) z := by
    have e : R.out i = z := (R.arm i).unique a
    rw [←e]
    exact R.outer i
  have same : R.spoke i = R.spoke p := R.out_edge p chord.right (R.not_arc i)
  have ys : G.Star y (R.arc i) (R.arc j) (R.spoke j) := by
    simpa only [j,Wheel.pn] using R.star j
  have zs : G.Star z (R.arc j) (R.spoke i) (R.arc p) := by
    rw [same]
    simpa only [p,Wheel.pn] using (R.star p).flip
  have uw : u ≠ w := by
    intro eq
    have h := R.inj eq
    apply R.nx4 (by rw [show R.n = 5 from n]) i
    change R.next (R.next p) = i
    rw [←h,R.np]
  change R.On v
  by_contra off
  have uv : u ≠ v := fun h => off ⟨_,h⟩
  have vw : v ≠ w := fun h => off ⟨_,h.symm⟩
  apply piece.flat
  exact ⟨x,y,z,R.arc j,R.spoke i,R.arc i,R.arc (R.prev i),R.spoke j,R.arc p,
    u,v,w,R.join j,chord.rev,R.join i,(R.star i).rotate.rotate.flip,ys,zs,
    R.incoming i,R.outer j,R.join p,uv,uw,vw⟩

theorem few_exits (n : (A.ring k).n = 5)
    (a : (A.ring k).Arm x z) (b : (A.ring k).Arm y w)
    (i : (A.ring k).Side x y) (j : (A.ring k).Side y z)
    (o : (A.ring k).On w) : (A.exits k).card ≤ 1 := by
  let D : Finset V := {x,y,z,w}
  have yx : w ≠ x := by rintro rfl; exact b.not_side i.rev
  have yz : w ≠ z := by rintro rfl; exact b.not_side j
  have cnt : D.card = 4 := by
    unfold D
    rw [card_insert_of_notMem (by simp [i.ne,a.ne,yx.symm]),
        card_insert_of_notMem (by simp [j.ne,b.ne]),card_pair yz.symm]
  have one : D ⊆ A.places k := by
    simp only [D,insert_subset_iff,singleton_subset_iff,mem_places]
    exact ⟨i.onL,j.onL,j.onR,o⟩
  have two : A.exits k ⊆ A.places k :=
    fun _ p => mem_places.mpr (mem_seats.mp (exits_sub p)).2
  have dis : Disjoint D (A.exits k) := by
    apply disjoint_left.mpr
    intro u m t
    obtain ⟨v,arm,off,_⟩ := (mem_filter.mp t).2
    apply off
    simp only [D,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact a.unique arm ▸ j.onR
    · exact b.unique arm ▸ o
    · exact (A.other_arm a j.onR).unique arm ▸ i.onL
    · exact (A.other_arm b o).unique arm ▸ j.onL
  have count := card_le_card (union_subset one two)
  rw [card_union_of_disjoint dis,cnt,card_places,n] at count
  omega

theorem five_exits [Fintype C] (piece : G.Piece) (mult : 1 < Fintype.card C)
    (n : (A.ring k).n = 5) : A.seats k ⊆ A.exits k := by
  let R := A.ring k
  have forbid (i : R.Pos) (a : R.Arm (R.v i) (R.v (R.next (R.next i)))) : False := by
    have u := chord_flags (A := A) (k := k) piece n i a
    have b := few_exits n a (R.arm (R.next i)) (R.side i) (R.side _) u
    have := two_exits (A := A) piece mult k
    omega
  intro x p
  obtain ⟨h,i,rfl⟩ := mem_seats.mp p
  have full := (mem_solid.mp h).2
  have g := R.arm i
  refine mem_filter.mpr ⟨mem_univ _,_,g,?_,fun l => full ⟨_,g.adj,l⟩⟩
  rintro ⟨j,eq⟩
  have a : R.Arm (R.v i) (R.v j) := eq.symm ▸ g
  rcases five_cases R.toWheel n i j with rfl|rfl|rfl|rfl|rfl
  · exact a.ne rfl
  · exact a.not_side (R.side i)
  · exact a.not_side (R.side j).rev
  · exact forbid i a
  · exact forbid j (A.other_arm a ⟨_,rfl⟩)

end Network.Net.Family
end

/-! The pentagons and the global inequality. -/
noncomputable section
open scoped Classical
open Finset
namespace Network.Net.Family
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S}
  {k l m : C} {x y z w u : V} {e d : E}

variable [Fintype V] [Fintype C]

theorem pentagon (opt : A.Many) (n : (A.ring k).n = 5)
    (ex : A.seats k ⊆ A.exits k) (zero : (A.demands k).card = 0) :
    A.Balanced k := by
  have pay := A.credit k
  have totals := A.part k
  have gaps := A.spaces k
  unfold Balanced
  by_cases flags : 0 < (A.flags k).card
  · have le := card_le_card ex
    have a := A.flank_bound k
    have b := A.around k
    omega
  have plain : ∀ x, (A.ring k).On x → ¬G.Marked x := by
    intro x v m
    exact flags (card_pos.mpr ⟨x,mem_flags.mpr (mark_of_on v m)⟩)
  by_cases link : ∃ x l, A.Direct k x l
  · obtain ⟨x,l,d⟩ := link
    by_cases h : 0 < (A.solo k).card
    · omega
    let R := A.ring k
    have p : ∃ i, R.v i = x := by obtain ⟨_,_,a,_⟩ := d; exact a.1
    obtain ⟨i,rfl⟩ := p
    have send : A.Sends k l := by
      refine ⟨n,?_⟩
      rintro _ ⟨j,rfl⟩
      refine R.propagate (fun u => A.Direct k (R.v u) l) i d ?_ j
      intro p b
      have s := R.side p
      by_cases has : ∃ m, A.Direct k (R.v (R.next p)) m
      · obtain ⟨m,g⟩ := has
        exact (b.same_adj s g).symm ▸ g
      have v : R.v (R.next p) ∈ A.seats k := mem_seats.mpr
        ⟨mem_solid.mpr ⟨R.on_not_leaf s.onR,plain _ s.onR⟩,s.onR⟩
      obtain ⟨z,_,m⟩ := solo_exit (ex v) (fun a r => has ⟨a,r⟩) s.rev (.inr ⟨l,b⟩)
      exact False.elim (h (card_pos.mpr ⟨z,m⟩))
    have g : 0 < (A.grant k).card := card_pos.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,send⟩⟩
    omega
  have t := opt.free_count n plain ex (fun v i m => link ⟨v,i,m⟩)
  unfold Family.pay at *
  omega

theorem within_piece (opt : A.Many) (piece : G.Piece) :
    6 * Fintype.card C ≤ G.solid.card + 2 := by
  have big : ∀ k, 5 ≤ (A.ring k).n := fun k =>
    Classical.byContradiction fun n => piece.flat (A.trinode k n (A.ring k).first)
  by_cases mult : 1 < Fintype.card C
  · by_cases paired : ∃ k l, A.Sends l k ∧ (A.ring k).n = 5
    · obtain ⟨k,l,h,n⟩ := paired
      exact h.all n piece.conn
    refine Nat.le_trans (A.balance ?_) (Nat.le_add_right _ _)
    intro k
    have u := big k
    by_cases five : (A.ring k).n = 5
    · have empty : A.demands k = ∅ := by
        ext l
        simp [demands,show ¬A.Sends l k from fun h => paired ⟨k,l,h,five⟩]
      exact pentagon opt five (five_exits piece mult five) (by simp [empty])
    obtain ⟨p,hp⟩ := (A.ring k).odd
    exact A.large_ring k (by omega) (fun n a => heptagon piece mult n a)
  by_cases pos : 0 < Fintype.card C
  · obtain ⟨k⟩ := Fintype.card_pos_iff.mp pos
    have sub : A.seats k ⊆ G.solid := filter_subset _ _
    have len := card_le_card sub
    have a := A.spaces k
    have b := A.part k
    have c := big k
    omega
  omega

end Network.Net.Family
end

/-! Translate the vertex count back through padding. Each old edge
contributes two incidences and every missing incidence gives a live tip. -/
noncomputable section
open scoped Classical
open Finset
namespace Network.Subcubic
variable {V E : Type} [Fintype V] [Fintype E] (G : Subcubic V E)

theorem handshaking : ∑ v, (G.row v).length = 2 * Fintype.card E := by
  let p := fun v e => e ∈ G.row v
  have row (v : V) : (G.row v).length = (@filter E (p v) (fun _ => Classical.propDecidable _) univ).card := by
    rw [←List.toFinset_card_of_nodup (G.distinct v)]
    congr 1
    ext e
    simp [p]
  have ends (e : E) : (@filter V (fun v => p v e) (fun _ => Classical.propDecidable _) univ).card = 2 := by
    obtain ⟨x,y,n,i,j,all⟩ := G.ends e
    have eq : (@filter V (fun v => p v e) (fun _ => Classical.propDecidable _) univ) = {x,y} := by
      ext v
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      refine ⟨all _,?_⟩
      rintro (rfl|rfl)
      · exact i
      exact j
    rw [eq,card_pair n]
  simp_rw [row]
  rw [Net.Family.transpose _ p]
  simp only [ends,sum_const,smul_eq_mul,card_univ,Nat.mul_comm]

omit [Fintype E] in
theorem core_size : G.pad.cores.card ≤ Fintype.card V := by
  rw [←card_univ]
  apply card_le_card_of_injOn unpad (fun _ _ => mem_univ _)
  intro x i y j eq
  have := congrArg (Sum.inl (β := Tip V)) eq
  exact (old_nonleaf (Net.mem_cores.mp i)).symm.trans
    (this.trans (old_nonleaf (Net.mem_cores.mp j)))

omit [Fintype E] in
theorem padding_size : ∑ v, (G.spare v).length ≤ G.pad.tips.card := by
  let f := fun v i => (Sum.inr (v,i) : Vert V)
  let L := fun v => (G.spare v).toFinset.image (f v)
  have sz (v : V) : (L v).card = (G.spare v).length := by
    have inj : Function.Injective (f v) := fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2
    have d : (G.spare v).Nodup := (Catalog.fin 3).nodup.sublist (List.take_sublist _ _)
    exact (card_image_of_injective _ inj).trans (List.toFinset_card_of_nodup d)
  have sep : (↑(univ : Finset V) : Set V).PairwiseDisjoint L := by
    intro v _ w _ n
    apply disjoint_left.mpr
    intro t i j
    obtain ⟨a,_,rfl⟩ := mem_image.mp i
    obtain ⟨b,_,eq⟩ := mem_image.mp j
    exact n (Prod.mk.inj (Sum.inr.inj eq.symm)).1
  have sub : univ.biUnion L ⊆ G.pad.tips := by
    intro t h
    obtain ⟨v,_,p⟩ := mem_biUnion.mp h
    obtain ⟨i,m,rfl⟩ := mem_image.mp p
    have u := attached (G := G) (t := (v,i)) (List.mem_toFinset.mp m)
    exact Net.mem_tips.mpr ⟨⟨_,u.right⟩,G.tip_leaf _⟩
  have h := card_le_card sub
  rw [card_biUnion sep] at h
  simpa only [sz] using h

theorem padding :
    3 * Fintype.card V ≤ G.pad.tips.card + 2 * Fintype.card E := by
  have add (v : V) : (G.spare v).length + (G.row v).length = 3 := by
    rw [spare_len]
    have := G.degree v
    omega
  have eq : ∑ v, ((G.spare v).length + (G.row v).length) = Fintype.card V * 3 := by
    simp only [add,sum_const,smul_eq_mul,card_univ]
  rw [sum_add_distrib,G.handshaking] at eq
  have := G.padding_size
  omega

end Network.Subcubic
end

/-! The vertex-count form of the cycle-rank bound. -/
noncomputable section
open scoped Classical

namespace Network.Net
variable {V E : Type} [Fintype V] {G : Net V E}

theorem Piece.bound (piece : G.Piece) (M : Catalog E) : G.Bound M := by
  intro f m
  obtain ⟨T,A,opt⟩ := Family.many m.state
  have h := Family.within_piece opt piece
  rw [Fintype.card_fin] at h
  have := piece.pay_tips
  omega

theorem cycle_bound (M : Catalog E) (conn : G.Connected) : G.Bound M := by
  suffices step : ∀ n, ∀ H : Net V E, H.cores.card ≤ n → H.Connected → H.Bound M from
    fun {_} h => step _ _ le_rfl conn h
  intro n
  induction n with
  | zero =>
    intro H sz c
    exact small_bound c M (by omega)
  | succ n ih =>
    intro H sz c
    by_cases small : H.cores.card ≤ 1
    · exact small_bound c M small
    by_cases cut : Nonempty H.Cross
    · obtain ⟨b⟩ := cut
      have := b.fewer
      have := b.rev.fewer
      exact b.bound (ih _ (by omega) (b.connected c)) (ih _ (by omega) (b.rev.connected c))
    by_cases tri : Nonempty H.Triangle
    · obtain ⟨T⟩ := tri
      have := T.fewer
      exact T.bound (ih T.reduced (by omega) (T.fan.connected c))
    exact Piece.bound ⟨c,by omega,fun b => cut ⟨b⟩,fun t => tri ⟨t⟩⟩ M

#print axioms cycle_bound
end Network.Net

namespace Network.Subcubic
variable {V E : Type} [Fintype V] [Fintype E] {G : Subcubic V E}

/-- Three times the resistance is at most the dimension of the cycle space. -/
theorem cycle_rank (N : Catalog V) (M : Catalog E) (conn : G.Connected)
    {f : Paint E} (opt : G.Optimal M f) :
    3 * M.cost f + Fintype.card V ≤ Fintype.card E + 1 := by
  have b : G.pad.Bound (M.sum (tips N)) := fun {_} h =>
    Net.cycle_bound (M.sum (tips N)) (connected conn) h
  obtain ⟨g,m,u⟩ := b.use
  have h := (opt _ (proper_trim m.1)).trans (trim_cost g M N)
  have := G.core_size
  have := G.padding
  omega

#print axioms cycle_rank
end Network.Subcubic
end

/-! The cycle-rank bound in Mathlib's SimpleGraph model. -/
noncomputable section
namespace CubicPacking
open SimpleGraph Network Proof

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The resistance bound holds also for the two excluded graphs. -/
theorem cycle_rank (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3) :
    3 * resistance G + Fintype.card V ≤ Fintype.card G.edgeSet + 1 := by
  obtain ⟨f,_,c⟩ := exists_after G ∅
  let g := digit.symm ∘ f
  have eq : digit ∘ g = f := funext fun e => digit.apply_symm_apply (f e)
  have h : Count G (digit ∘ g) = afterDeleting G ∅ := by rwa [eq]
  have p := Subcubic.cycle_rank (allOf V) (allOf G.edgeSet) (connected G bound conn)
    (off G bound h).optimal
  rw [←count G g,h] at p
  exact p

theorem cubic_resistance (conn : G.Connected) (cub : G.IsRegularOfDegree 3) :
    6 * resistance G ≤ Fintype.card V + 2 := by
  have bound : ∀ x, G.degree x ≤ 3 := fun x => (cub x).le
  have rank := cycle_rank G conn bound
  have handshake := (model G bound).handshaking
  have reg (x : V) : G.degree x = 3 := cub x
  simp only [Proof.degree,reg,Finset.sum_const,smul_eq_mul,Finset.card_univ] at handshake
  omega

/-- Existence with optimal fourth color, the vertex-count bound, and
separation measured directly by the distance in the original line graph. -/
theorem bounded_packing (conn : G.Connected) (cub : G.IsRegularOfDegree 3)
    (notP : ¬Nonempty (G ≃g Petersen)) (notT : ¬Nonempty (G ≃g Tietze)) :
    ∃ f : G.edgeSet → Fin 4, Partial G f ∧
      (∀ ⦃e d⦄, e ≠ d → f e = 3 → f d = 3 → 4 ≤ G.lineGraph.dist e d) ∧
      Count G f = resistance G ∧ 6 * Count G f ≤ Fintype.card V + 2 := by
  have bound : ∀ x, G.degree x ≤ 3 := fun x => (cub x).le
  obtain ⟨f,h,_,v⟩ := Subcubic.minimum_packing (allOf V) (allOf G.edgeSet)
    (connected G bound conn) ((named G bound conn).mpr ⟨notP,notT⟩)
  have p := (packing G bound conn f).mpr h
  have r := minimum G bound v p.1
  exact ⟨_,p.1,p.2,r,by rw [r]; exact cubic_resistance G conn cub⟩

#print axioms cycle_rank
#print axioms cubic_resistance
#print axioms bounded_packing

end CubicPacking
end
