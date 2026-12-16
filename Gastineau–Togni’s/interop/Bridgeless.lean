import CycleRank

/-!
# The bridgeless bound

A connected bridgeless cubic graph other than Petersen has resistance
at most one sixth of its order. We use the charging argument in
CycleRank and identify the fully linked pair of pentagons.
-/

/-! Two fully linked pentagons force the Petersen labeling.
Adjacent images are forbidden by the switch on a square. -/

noncomputable section
open scoped Classical
open Packing.Local
namespace Network.Net
variable {V E C : Type} {G : Net V E}

namespace Ring
variable {R : G.Ring} {x y z t : V}

theorem nonneighbors (n : R.n = 5) (m : R.On x) :
    ∃ u v, ∀ y, R.On y → y ≠ x → ¬R.Side x y → y = u ∨ y = v := by
  obtain ⟨i,rfl⟩ := m
  refine ⟨R.v (R.next (R.next i)),R.v (R.prev (R.prev i)),?_⟩
  rintro _ ⟨j,rfl⟩ ne off
  rcases Family.five_cases R.toWheel n i j with h|h|h|h|h
  · exact False.elim (ne (congrArg R.v h.symm))
  · exact False.elim (off (h ▸ R.side i))
  · exact False.elim (off (h ▸ (R.side j).rev))
  · exact .inl (congrArg R.v h.symm)
  · right
    rw [← h]
    simp

theorem forced_side (n : R.n = 5) (m : R.On x)
    (a : R.On y) (b : R.On z) (c : R.On t)
    (ay : y ≠ x) (bz : z ≠ x) (ct : t ≠ x) (ab : y ≠ z)
    (ca : t ≠ y) (cb : t ≠ z) (hy : ¬R.Side x y) (hz : ¬R.Side x z) :
    R.Side x t := by
  by_contra ht
  obtain ⟨u,v,h⟩ := nonneighbors n m
  rcases h y a ay hy with rfl|rfl <;> rcases h z b bz hz with eq|eq <;>
    rcases h t c ct ht with g|g <;> grind

end Ring

namespace Family
variable {S : G.State C} {A : Family S} {k l : C}

/-- The pentagon coordinates use the same index for both ends of each link. -/
theorem Sends.chords (h : A.Sends k l) (n : (A.ring l).n = 5) :
    ∃ u v : Fin 5 → V, Function.Injective u ∧ Function.Injective v ∧
      (∀ i j, u i ≠ v j) ∧ (∀ i, G.Adj (u i) (v i)) ∧
      (∀ i, G.Adj (u i) (u (i+1))) ∧ (∀ i, G.Adj (v i) (v (i+2))) := by
  let R := A.ring k
  have size : R.n = 5 := h.1
  let p (i : Fin 5) : R.Pos := ⟨i.val, by omega⟩
  let u := fun i => R.v (p i)
  let v := fun i => R.out (p i)
  have hu : Function.Injective u := by
    intro i j eq
    exact Fin.ext (congrArg (@Fin.val R.n) (R.inj eq))
  have arm (i : Fin 5) : (A.ring k).Arm (u i) (v i) := R.arm (p i)
  have hv : Function.Injective v := by
    intro i j eq
    exact hu (A.unique_source (arm i) (eq.symm ▸ arm j))
  have lands (i : Fin 5) : (A.ring l).On (v i) := by
    obtain ⟨_,w,a,b⟩ := h.2 (u i) (arm i).1
    exact a.unique (arm i) ▸ b
  have side (i : Fin 5) : R.Side (u i) (u (i+1)) := by
    have q : p (i+1) = R.next (p i) := by
      apply Fin.ext
      simp only [p,Fin.val_add,Wheel.next_val]
      change (i.val + 1) % 5 = if i.val + 1 < R.n then i.val + 1 else 0
      split <;> omega
    unfold u
    rw [q]
    exact R.side _
  have off (i : Fin 5) : ¬(A.ring l).Side (v i) (v (i+1)) :=
    no_square h.ne (arm i) (arm (i+1)) (side i)
  refine ⟨u,v,hu,hv,?_,fun i => (arm i).adj,?_,?_⟩
  · intro i j e
    exact h.ne (A.owner ((arm i).1) (e.symm ▸ lands j))
  · intro i
    obtain ⟨d,e,_⟩ := side i
    exact ⟨d,e⟩
  · intro i
    have g : ¬(A.ring l).Side (v i) (v (i+4)) := by
      have ht := off (i+4)
      rw [show i+4+1=i from (by clear ht; revert i; decide)] at ht
      exact fun s => ht s.rev
    have sep : ∀ i : Fin 5, i+1 ≠ i ∧ i+4 ≠ i ∧ i+2 ≠ i ∧ i+1 ≠ i+4 ∧
        i+2 ≠ i+1 ∧ i+2 ≠ i+4 := by decide
    obtain ⟨a,b,c,d,e,f⟩ := sep i
    obtain ⟨w,j,_⟩ := Ring.forced_side n (lands i) (lands (i+1)) (lands (i+4))
      (lands (i+2)) (hv.ne a) (hv.ne b) (hv.ne c) (hv.ne d)
      (hv.ne e) (hv.ne f) (off i) g
    exact ⟨w,j⟩

end Family
end Network.Net
end

noncomputable section
open Packing.Local
namespace Network.Net
variable {V E : Type} {G : Net V E}

-- On the second pentagon the inverse of the step 2 is the step 3.
def mateIndex (i : Nat) : Fin 5 := ⟨(if i < 5 then i else 3*i) % 5, by omega⟩

theorem decodeIndex : ∀ i j : Fin 10, (i.val < 5 ↔ j.val < 5) →
    mateIndex i = mateIndex j → i.val = j.val := by decide +kernel

theorem decodeSide : ∀ i j : Fin 10, edge i j ∈ P →
    if i.val < 5 then
      if j.val < 5 then mateIndex i + 1 = mateIndex j ∨ mateIndex j + 1 = mateIndex i
      else mateIndex i = mateIndex j
    else
      if j.val < 5 then mateIndex i = mateIndex j
      else mateIndex i + 2 = mateIndex j ∨ mateIndex j + 2 = mateIndex i := by
  decide +kernel

theorem petersen_of_links (u v : Fin 5 → V) (a : Function.Injective u)
    (b : Function.Injective v) (d : ∀ i j, u i ≠ v j) (f : ∀ i, G.Adj (u i) (v i))
    (h : ∀ i, G.Adj (u i) (u (i+1))) (k : ∀ i, G.Adj (v i) (v (i+2))) :
    G.Petersen := by
  let w := fun (i : Nat) => if i < 5 then u (mateIndex i) else v (mateIndex i)
  refine ⟨w,?_,?_⟩
  · intro i j hi hj e
    unfold w at e
    split_ifs at e with p q q
    · exact decodeIndex ⟨i,hi⟩ ⟨j,hj⟩ (iff_of_true p q) (a e)
    · exact False.elim (d _ _ e)
    · exact False.elim (d _ _ e.symm)
    exact decodeIndex ⟨i,hi⟩ ⟨j,hj⟩ (iff_of_false p q) (b e)
  intro i j hi hj e
  have t := decodeSide ⟨i,hi⟩ ⟨j,hj⟩ e
  unfold w
  dsimp only at t
  split_ifs at t ⊢ with p q q
  · rcases t with m|m
    · rw [←m]
      exact h _
    rw [←m]
    exact (h _).reverse
  · rw [t]
    exact f _
  · rw [t]
    exact (f _).reverse
  rcases t with m|m
  · rw [←m]
    exact k _
  rw [←m]
  exact (k _).reverse

end Network.Net
end

noncomputable section
open scoped Classical
open Finset
namespace Network.Net
variable {V E : Type} {G : Net V E} [Fintype V]

theorem Triangle.two_fewer (T : G.Triangle) :
    T.reduced.cores.card + 2 ≤ G.cores.card := by
  have incl : T.reduced.cores ∪ {T.y,T.z} ⊆ G.cores := by
    refine union_subset ?_ (insert_subset (mem_cores.mpr T.ys.not_leaf)
      (singleton_subset_iff.mpr (mem_cores.mpr T.zs.not_leaf)))
    intro x m
    rw [mem_cores] at m ⊢
    intro leaf
    exact m (T.fan.leaf (T.leaf_out leaf) leaf)
  have dis : Disjoint T.reduced.cores {T.y,T.z} := by
    apply disjoint_left.mpr
    intro x i j
    simp only [mem_insert,mem_singleton] at j
    rcases j with rfl | rfl
    · exact mem_cores.mp i (T.fan.pendant T.yR T.xy.ne.symm)
    exact mem_cores.mp i (T.fan.pendant T.zR T.zx.ne)
  have count := card_le_card incl
  rw [card_union_of_disjoint dis,card_pair T.yz.ne] at count
  exact count

theorem Triangle.save (T : G.Triangle) (conn : G.Connected) (M : Catalog E)
    {f : Paint E} (opt : G.Minimum M f) :
    6 * M.cost f + G.tips.card ≤ G.cores.card := by
  have h : T.reduced.Bound M := fun {_} u =>
    cycle_bound M (T.fan.connected conn) u
  obtain ⟨_,mg,u⟩ := h.use
  obtain ⟨p,hp,v⟩ := T.raise_minimum M mg
  have := (opt.2 p hp).trans v
  have := T.two_fewer
  have := T.tips_le
  omega

end Network.Net
namespace Network.Subcubic
variable {V E : Type} {G : Subcubic V E}

theorem pad_cross (b : G.pad.Cross) : ∃ e, G.Bridge e := by
  have px := b.src
  have py := b.dst
  have j := b.edge
  rw [←old_nonleaf b.full,←old_nonleaf b.far] at j
  rw [←old_nonleaf b.full] at px
  rw [←old_nonleaf b.far] at py
  cases e : b.e with
  | inr t =>
    rw [e] at j
    exact False.elim (j.ne (congrArg Sum.inl
      ((port.mp j.left).1.trans (port.mp j.right).1.symm)))
  | inl d =>
    rw [e] at j
    refine ⟨d,fun x => b.part (.inl x),
      ⟨_,_,original.mp j.left,original.mp j.right,px,py⟩,?_⟩
    intro x y a i k u v
    exact Sum.inl.inj ((b.only (u := .inl x) (v := .inl y) (d := .inl a) (original.mpr i) (original.mpr k) u v).trans e)

end Network.Subcubic
namespace CubicPacking.Proof
open SimpleGraph Network
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bridge_of_cut (bound : ∀ x, G.degree x ≤ 3) {e : G.edgeSet}
    (h : (model G bound).Bridge e) : G.IsBridge (e : Sym2 V) := by
  obtain ⟨P,⟨x,y,i,j,px,ny⟩,only⟩ := h
  have ne : x ≠ y := fun eq => ny (eq ▸ px)
  have es : (e : Sym2 V) = s(x,y) := Sym2.eq_of_ne_mem ne
    ((incident G bound).mp i) ((incident G bound).mp j)
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
  let K := G \ fromEdgeSet {s(x,y)}
  have closed : ∀ u v, K.Adj u v → P u → P v := by
    intro u v a p
    by_contra q
    have m := K.mem_edgeSet.mpr a
    simp only [K,edgeSet_sdiff,edgeSet_fromEdgeSet,edgeSet_sdiff_sdiff_isDiag] at m
    let d : G.edgeSet := ⟨s(u,v),m.1⟩
    have eq : d = e := only
      ((incident G bound).mpr (Sym2.mem_mk_left _ _))
      ((incident G bound).mpr (Sym2.mem_mk_right _ _)) p q
    exact m.2 ((congrArg Subtype.val eq).trans es)
  have reach : ∀ {u v} (_ : K.Walk u v), P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons a w ih => exact fun p => ih (closed _ _ a p)
  rw [es,isBridge_iff]
  refine ⟨G.mem_edgeSet.mp (es ▸ e.property),?_⟩
  rintro ⟨w⟩
  exact ny (reach w px)

end CubicPacking.Proof
end

noncomputable section
open scoped Classical
open Finset
namespace Network.Net
variable {V E C : Type} [Fintype V] {G : Net V E} {S : G.State C}

/-- If a piece has at least two defects, it has six vertices of degree
three per defect unless it is Petersen. With a single defect we use its
five distinct positions. -/
theorem Family.separated [Fintype C] {A : Family S} (opt : A.Many)
    (piece : G.Piece) (np : ¬G.Petersen) :
    6 * Fintype.card C ≤ G.cores.card + 1 ∧
      (1 < Fintype.card C → 6 * Fintype.card C + G.tips.card ≤ G.cores.card) := by
  have big : ∀ k, 5 ≤ (A.ring k).n := fun k =>
    Classical.byContradiction fun n => piece.flat (A.trinode k n (A.ring k).first)
  by_cases mult : 1 < Fintype.card C
  · have paired : ¬∃ k l, A.Sends l k ∧ (A.ring k).n = 5 := by
      rintro ⟨k,l,d,n⟩
      obtain ⟨u,v,a,b,c,f,h,g⟩ := d.chords n
      exact np (petersen_of_links u v a b c f h g)
    have all : ∀ k, A.Balanced k := by
      intro k
      have u := big k
      by_cases five : (A.ring k).n = 5
      · have empty : A.demands k = ∅ := by
          ext l
          simp [Family.demands,show ¬A.Sends l k from fun h => paired ⟨k,l,h,five⟩]
        exact Family.pentagon opt five (Family.five_exits piece mult five) (by simp [empty])
      obtain ⟨p,hp⟩ := (A.ring k).odd
      exact A.large_ring k (by omega) (fun n a => Family.heptagon piece mult n a)
    have := A.balance all
    have := piece.pay_tips
    omega
  by_cases pos : 0 < Fintype.card C
  · obtain ⟨k⟩ := Fintype.card_pos_iff.mp pos
    have sub : A.places k ⊆ G.cores := fun _ i =>
      mem_cores.mpr ((A.ring k).on_not_leaf (Family.mem_places.mp i))
    have len := card_le_card sub
    rw [A.card_places] at len
    have := big k
    omega
  omega

theorem fewer_defects (conn : G.Connected) (free : G.Cross → False) (np : ¬G.Petersen)
    (M : Catalog E) {f : Paint E} (mf : G.Minimum M f) :
    6 * M.cost f ≤ G.cores.card + 1 ∧
      (1 < M.cost f → 6 * M.cost f + G.tips.card ≤ G.cores.card) := by
  by_cases small : G.cores.card ≤ 1
  · have := small_bound conn M small mf
    omega
  by_cases tri : Nonempty G.Triangle
  · obtain ⟨T⟩ := tri
    have := T.save conn M mf
    omega
  have pc : G.Piece := ⟨conn,by omega,free,fun t => tri ⟨t⟩⟩
  obtain ⟨_,_,best⟩ := Family.many mf.state
  simpa only [Fintype.card_fin] using Family.separated best pc np

end Network.Net

namespace Network.Subcubic
variable {V E : Type} [Fintype V] [Fintype E] {G : Subcubic V E}

theorem bridgeless_bound (N : Catalog V) (M : Catalog E) (conn : G.Connected)
    (free : ∀ e, ¬G.Bridge e) (np : ¬G.Petersen)
    {f : Paint E} (opt : G.Optimal M f) :
    6 * M.cost f ≤ Fintype.card V + 1 ∧
      (Fintype.card V + 3 ≤ Fintype.card E → 3 * M.cost f + Fintype.card V ≤ Fintype.card E) := by
  have no : G.pad.Cross → False := by
    intro b
    obtain ⟨e,j⟩ := pad_cross b
    exact free e j
  have skip : ¬G.pad.Petersen := by
    rintro ⟨U⟩
    exact np (core_iso conn U Packing.Local.fullP (by decide))
  obtain ⟨g,mg⟩ := G.pad.minimum (M.sum (tips N))
  have := Net.fewer_defects (connected conn) no skip (M.sum (tips N)) mg
  have h := (opt _ (proper_trim mg.1)).trans (trim_cost g M N)
  have := G.core_size
  have := G.padding
  omega

end Network.Subcubic

namespace CubicPacking
open SimpleGraph Network Proof
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem bridgeless_bound (conn : G.Connected) (bound : ∀ x, G.degree x ≤ 3)
    (free : ∀ e, ¬G.IsBridge e) (np : ¬Nonempty (G ≃g Petersen)) :
    6 * resistance G ≤ Fintype.card V + 1 ∧
      (Fintype.card V + 3 ≤ Fintype.card G.edgeSet →
        3 * resistance G + Fintype.card V ≤ Fintype.card G.edgeSet) := by
  have no (e : G.edgeSet) : ¬(model G bound).Bridge e :=
    fun j => free _ (bridge_of_cut G bound j)
  have skip : ¬(model G bound).Petersen :=
    fun p => np ((isomorphic G bound conn pMap pView).mp p)
  obtain ⟨f,_,c⟩ := exists_after G ∅
  let g := digit.symm ∘ f
  have eq : digit ∘ g = f := funext fun e => digit.apply_symm_apply (f e)
  have h : Count G (digit ∘ g) = afterDeleting G ∅ := by rwa [eq]
  have b := Subcubic.bridgeless_bound (allOf V) (allOf G.edgeSet) (connected G bound conn)
    no skip (off G bound h).optimal
  rw [←count G g,h] at b
  exact b

/-- In a connected bridgeless cubic graph other than Petersen,
at least eight ninths of the edges can receive ordinary colors. -/
theorem eight_ninths (conn : G.Connected) (cub : G.IsRegularOfDegree 3)
    (free : ∀ e, ¬G.IsBridge e) (np : ¬Nonempty (G ≃g Petersen)) :
    6 * resistance G ≤ Fintype.card V ∧ 9 * resistance G ≤ Fintype.card G.edgeSet := by
  have bound : ∀ x, G.degree x ≤ 3 := fun x => (cub x).le
  have le := (bridgeless_bound G conn bound free np).1
  have handshake := (model G bound).handshaking
  have reg (x : V) : G.degree x = 3 := cub x
  simp only [Proof.degree,reg,Finset.sum_const,smul_eq_mul,Finset.card_univ] at handshake
  omega

#print axioms bridgeless_bound
#print axioms eight_ninths
end CubicPacking
end
