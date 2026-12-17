import SmallCuts

/-!
# Gluing across an arbitrary cut

For a position where the two words disagree, correct it on one side
by a Kempe interchange. This changes at most one other position.
At a best pair of words both sides must pay for the repair with some
agreement. A particular agreement can be charged at most twice.
-/
noncomputable section
open scoped Classical
open Finset
namespace Network.Boundary
open Hue

abbrev Word (n : Nat) := Fin n → Hue
variable {n : Nat}

def same (u v : Word n) := univ.filter fun i => u i = v i
def diff (u v : Word n) := univ.filter fun i => u i ≠ v i

@[simp] theorem same_iff {u v : Word n} {i} : i ∈ same u v ↔ u i = v i := by simp [same]
@[simp] theorem diff_iff {u v : Word n} {i} : i ∈ diff u v ↔ u i ≠ v i := by simp [diff]

theorem flip_same (u v : Word n) : same v u = same u v := by
  ext; simp [eq_comm]

theorem add_up (u v : Word n) : (same u v).card + (diff u v).card = n := by
  have dis : Disjoint (same u v) (diff u v) :=
    disjoint_left.mpr fun _ a b => (diff_iff.mp b) (same_iff.mp a)
  have eq : same u v ∪ diff u v = univ := by
    ext i
    simp only [mem_union,same_iff,diff_iff,mem_univ,iff_true]
    exact Classical.em _
  rw [← card_union_of_disjoint dis,eq,card_univ,Fintype.card_fin]

abbrev Track (n : Nat) := Fin n → Hue → Fin n → Prop
def Unique (R : Track n) := ∀ j a i k, R j a i → R j a k → i = k

/-- At every word one can fix a pairing for each pair of colors.
If a change at i affects j, then j and the new color there determine i. -/
def Flexible (W : Word n → Prop) :=
  ∀ u, W u → ∃ R : Track n, Unique R ∧
    ∀ i a, u i ≠ a → ∃ w, W w ∧ w i = a ∧
      (∀ j, j ≠ i → w j ≠ u j → R j (w j) i) ∧
      ∀ j k, j ≠ i → k ≠ i → w j ≠ u j → w k ≠ u k → j = k

/-- A request to fix i at the expense of j. -/
def Request (W : Word n → Prop) (R : Track n) (u v : Word n) (i j : Fin n) :=
  u i ≠ v i ∧ u j = v j ∧
  ∃ w, W w ∧ w i = v i ∧ w j ≠ u j ∧ R j (w j) i ∧
       ∀ k, k ≠ i → k ≠ j → w k = u k

def Best (U V : Word n → Prop) (u v : Word n) :=
  ∀ s t, U s → V t → (same s t).card ≤ (same u v).card

variable {U W : Word n → Prop} {u v : Word n} {R S : Track n} {i j k : Fin n}

theorem request_at (h : Flexible U) (p : U u) (q : W v) (opt : Best U W u v) :
    ∃ R, Unique R ∧ ∀ i, u i ≠ v i → ∃ j, Request U R u v i j := by
  obtain ⟨R,un,can⟩ := h u p
  refine ⟨R,un,?_⟩
  intro i ne
  obtain ⟨w,a,b,c,d⟩ := can i (v i) ne
  have paid : ∃ j, u j = v j ∧ w j ≠ u j := by
    by_contra! hn
    have more : same u v ⊂ same w v := by
      constructor
      · intro t mt
        have eq := same_iff.mp mt
        exact same_iff.mpr ((hn _ eq).trans eq)
      · exact fun sub => ne (same_iff.mp (sub (same_iff.mpr b)))
    exact Nat.not_lt_of_ge (opt w v a q) (card_lt_card more)
  obtain ⟨j,eq,diff⟩ := paid
  have ji : j ≠ i := fun e => ne (e ▸ eq)
  refine ⟨j,ne,eq,w,a,b,diff,c j ji diff,?_⟩
  intro k ki kj
  by_contra bad
  exact kj (d k j ki ji bad diff)

theorem opposite (opt : Best U W u v)
    (l : Request U R u v i j) (r : Request W S v u k j) : i = k := by
  by_contra ik
  have ki : k ≠ i := fun he => ik he.symm
  obtain ⟨a,m,s,p,f,_,_,keep⟩ := l
  obtain ⟨b,_,t,q,g,_,_,hold⟩ := r
  have ij : i ≠ j := fun e => a (e.symm ▸ m)
  have kj : k ≠ j := fun e => b (e.symm ▸ m.symm)
  let T := (same u v).erase j
  have su : T ⊆ same s t := by
    intro x hx
    obtain ⟨xj,h⟩ := mem_erase.mp hx
    have eq := same_iff.mp h
    have xi : x ≠ i := fun e => a (e ▸ eq)
    have xk : x ≠ k := fun e => b (e ▸ eq.symm)
    exact same_iff.mpr ((keep _ xi xj).trans (eq.trans (hold _ xk xj).symm))
  have fi : i ∈ same s t := same_iff.mpr (f.trans (hold _ ik ij).symm)
  have fk : k ∈ same s t := same_iff.mpr ((keep _ ki kj).trans g.symm)
  have more : insert i T ⊂ same s t := by
    refine ⟨insert_subset fi su,fun sub => ?_⟩
    exact b (same_iff.mp (mem_erase.mp ((mem_insert.mp (sub fk)).resolve_left ki)).2).symm
  have hi : i ∉ T := fun h => a (same_iff.mp (mem_erase.mp h).2)
  have pos : 0 < (same u v).card := card_pos.mpr ⟨j,same_iff.mpr m⟩
  have bad := card_lt_card more
  rw [card_insert_of_notMem hi,show T.card = (same u v).card - 1 from
    card_erase_of_mem (same_iff.mpr m)] at bad
  have := opt s t p q
  omega

def requests (U : Word n → Prop) (R : Track n) (u v : Word n) (j : Fin n) :=
  univ.filter fun i => Request U R u v i j

@[simp] theorem req_iff : i ∈ requests U R u v j ↔ Request U R u v i j := by
  simp [requests]

theorem bill (h : ∀ i, u i ≠ v i → ∃ j, Request U R u v i j) :
    (diff u v).card ≤ ∑ j ∈ same u v, (requests U R u v j).card := by
  apply le_trans _ (card_biUnion_le (s := same u v) (t := requests U R u v))
  apply card_le_card
  intro i t
  obtain ⟨j,p⟩ := h i (diff_iff.mp t)
  exact mem_biUnion.mpr ⟨j,same_iff.mpr p.2.1,req_iff.mpr p⟩

theorem separate (r : Request U R u v i j) :
    ∃ a, a ≠ u j ∧ R j a i := by
  obtain ⟨_,_,w,_,_,ne,b,_⟩ := r
  exact ⟨w j,ne,b⟩

theorem side_bound (un : Unique R) (j : Fin n) : (requests U R u v j).card ≤ 2 := by
  by_cases empty : (requests U R u v j).Nonempty
  · obtain ⟨i,m⟩ := empty
    obtain ⟨c,ne,h⟩ := separate (req_iff.mp m)
    by_cases extra : ∃ k ∈ requests U R u v j, k ≠ i
    · obtain ⟨k,f,nd⟩ := extra
      obtain ⟨d,dn,l⟩ := separate (req_iff.mp f)
      have tri : Tri c d (u j) := ⟨fun eq => nd (un _ _ _ _ l (eq ▸ h)),ne,dn⟩
      have sub : requests U R u v j ⊆ {i,k} := by
        intro t p
        obtain ⟨a,an,x⟩ := separate (req_iff.mp p)
        rcases tri.all a with rfl|rfl|eq
        · exact mem_insert.mpr (.inl (un _ _ _ _ x h))
        · exact mem_insert.mpr (.inr (mem_singleton.mpr (un _ _ _ _ x l)))
        · exact False.elim (an eq)
      exact (card_le_card sub).trans card_le_two
    · have sub : requests U R u v j ⊆ {i} := by
        intro k t
        exact mem_singleton.mpr (Classical.byContradiction fun e => extra ⟨k,t,e⟩)
      exact (card_le_card sub).trans (by simp)
  rw [not_nonempty_iff_eq_empty.mp empty]
  simp

theorem capacity (a : Unique R) (b : Unique S) (opt : Best U W u v) (j : Fin n) :
    (requests U R u v j).card + (requests W S v u j).card ≤ 2 := by
  by_cases l : (requests U R u v j).Nonempty
  · by_cases r : (requests W S v u j).Nonempty
    · obtain ⟨i,p⟩ := l
      obtain ⟨k,q⟩ := r
      have left : requests U R u v j ⊆ {k} :=
        fun _ m => mem_singleton.mpr (opposite opt (req_iff.mp m) (req_iff.mp q))
      have right : requests W S v u j ⊆ {i} :=
        fun _ m => mem_singleton.mpr (opposite opt (req_iff.mp p) (req_iff.mp m)).symm
      exact (Nat.add_le_add (card_le_card left) (card_le_card right)).trans (by simp)
    rw [not_nonempty_iff_eq_empty.mp r,card_empty,Nat.add_zero]
    exact side_bound a j
  rw [not_nonempty_iff_eq_empty.mp l,card_empty,Nat.zero_add]
  exact side_bound b j

theorem half_of_best (left : Flexible U) (right : Flexible W)
    (p : U u) (q : W v) (opt : Best U W u v) : 2 * (diff u v).card ≤ n := by
  obtain ⟨R,a,h⟩ := request_at left p q opt
  have rev : Best W U v u := by
    intro t s w z
    rw [flip_same s,flip_same u]
    exact opt _ _ z w
  obtain ⟨S,b,l⟩ := request_at right q p rev
  have cap : ∑ j ∈ same u v,
      ((requests U R u v j).card + (requests W S v u j).card) ≤
      ∑ _j ∈ same u v, 2 := sum_le_sum fun j _ => capacity a b opt j
  rw [sum_add_distrib,sum_const,smul_eq_mul] at cap
  have m := bill h
  have o := bill l
  rw [flip_same u] at o
  have ds : diff v u = diff u v := by ext; simp [ne_comm]
  rw [ds] at o
  have := add_up u v
  omega

theorem align (left : Flexible U) (right : Flexible W) (p : ∃ u, U u) (q : ∃ v, W v) :
    ∃ u v, U u ∧ W v ∧ 2 * (diff u v).card ≤ n := by
  let good := fun k => ∃ u v, U u ∧ W v ∧ (diff u v).card = k
  obtain ⟨a,l⟩ := p
  obtain ⟨b,r⟩ := q
  have ex : ∃ k, good k := ⟨_,a,b,l,r,rfl⟩
  obtain ⟨u,v,m,h,t⟩ := Nat.find_spec ex
  refine ⟨u,v,m,h,half_of_best left right m h ?_⟩
  intro s w i j
  have hn := Nat.find_min' ex (show good (diff s w).card from ⟨s,w,i,j,rfl⟩)
  have := add_up u v
  have := add_up s w
  omega

end Network.Boundary
end

/-!
Give the two incidences of every crossing edge independent leaf ends,
keeping the original labels for the comparison of internal defect sets.
-/
noncomputable section
open scoped Classical
namespace Network.Subcubic.Cut
open Net.Split

abbrev SV (V E : Type) := Net.Split.Vertex (Vert V) (Label V E)
abbrev SE (V E : Type) := Net.Split.Edge (Vert V) (Label V E)

variable {V E : Type} {n : Nat} {G : Subcubic V E} (D : G.Cut n)

def crossing : Label V E → Prop
  | .inl e => D.Port e
  | .inr _ => False

def splitNet : Net (SV V E) (SE V E) := net G.pad D.crossing

def point (b : Bool) (i : Fin n) : V := Classical.choose ((D.port i).end_at b)

theorem atPoint (b : Bool) (i : Fin n) :
    D.edge i ∈ G.row (D.point b i) ∧ D.side (D.point b i) = b :=
  Classical.choose_spec ((D.port i).end_at b)

def endpoint (b : Bool) (i : Fin n) : SV V E := .inr (.inl (D.point b i), .inl (D.edge i))

theorem independent (b : Bool) : Function.Injective (D.endpoint b) :=
  fun _ _ eq => D.inj (Sum.inl.inj (congrArg Prod.snd (Sum.inr.inj eq)))

theorem leaf (b : Bool) (i : Fin n) : D.splitNet.Leaf (D.endpoint b i) :=
  Net.Split.tip_leaf _ _ _

def index (b : Bool) (e : E) : SE V E :=
  if h : D.Port e then .inr (.inl (D.point b h.choose), .inl e) else .inl (.inl e)

theorem reaches (b : Bool) (i : Fin n) : D.splitNet.I (D.endpoint b i) (D.index b (D.edge i)) := by
  have q : (D.port i).choose = i := D.inj (D.port i).choose_spec
  rw [index,dif_pos (D.port i),q]
  exact ⟨rfl, original.mpr (D.atPoint b i).1, D.port i⟩

theorem atOld {x : V} {e : E} {b : Bool} (m : e ∈ G.row x) (h : D.side x = b) :
    D.index b e = label D.crossing (.inl x) (.inl e) := by
  by_cases t : D.Port e
  · obtain ⟨i,rfl⟩ := t
    have q : (D.port i).choose = i := D.inj (D.port i).choose_spec
    have a := D.atPoint b i
    have p := (D.port i).unique a.1 m (a.2.trans h.symm)
    rw [index,dif_pos (D.port i),q,p,label,if_pos (show D.crossing (.inl (D.edge i)) from D.port i)]
  rw [index,dif_neg t,label,if_neg (show ¬ D.crossing (.inl e) from t)]

def liftSide (b : Bool) (f : Paint E) : Paint (SE V E)
  | .inl (.inl e) => if D.Inside b e then f e else none
  | .inr (.inl x, .inl e) => if D.side x = b then f e else none
  | _ => none

variable {D} {b : Bool} {e : E} {f : Paint E}

theorem lifted (x : V) (m : e ∈ G.row x) (h : D.side x = b) :
    D.liftSide b f (D.index b e) = f e := by
  rw [D.atOld m h]
  by_cases t : D.Port e
  · rw [label,if_pos (show D.crossing (.inl e) from t),liftSide,if_pos h]
  have a := (D.classify m).resolve_left t
  rw [h] at a
  rw [label,if_neg (show ¬ D.crossing (.inl e) from t),liftSide,if_pos a]

theorem liftSome {x : Vert V} {l : Label V E} {c : Hue}
    (m : G.pad.I x l) (v : D.liftSide b f (label D.crossing x l) = some c) :
    ∃ y e, x = Sum.inl y ∧ l = Sum.inl e ∧ D.side y = b ∧ e ∈ G.row y ∧ f e = some c := by
  cases l with
  | inr t =>
    rw [label,if_neg (show ¬ D.crossing (.inr t) from id)] at v
    contradiction
  | inl e =>
    obtain ⟨y,rfl,r⟩ := on_old m
    refine ⟨y,e,rfl,rfl,?_,r,?_⟩
    · by_contra bad
      by_cases h : D.Port e
      · rw [label,if_pos (show D.crossing (.inl e) from h),liftSide,if_neg bad] at v
        contradiction
      have out : ¬D.Inside b e := fun t => bad (t y r)
      rw [label,if_neg (show ¬ D.crossing (.inl e) from h),liftSide,if_neg out] at v
      contradiction
    · by_cases h : D.Port e
      · rw [label,if_pos (show D.crossing (.inl e) from h),liftSide] at v
        split at v <;> first | assumption | contradiction
      rw [label,if_neg (show ¬ D.crossing (.inl e) from h),liftSide] at v
      split at v <;> first | assumption | contradiction

theorem Legal.liftSide_proper (p : D.Legal b f) : D.splitNet.Proper (D.liftSide b f) := by
  intro u c d t i j a s
  cases u with
  | inr l => exact Net.Split.tip_leaf G.pad D.crossing l _ _ i j
  | inl x =>
    obtain ⟨e,ie,rfl⟩ := Net.Split.source i
    obtain ⟨r,ir,rfl⟩ := Net.Split.source j
    obtain ⟨y,v,rfl,rfl,h,m,col⟩ := liftSome ie a
    obtain ⟨z,w,eq,rfl,_,o,paint⟩ := liftSome ir s
    have yz := Sum.inl.inj eq
    subst z
    rw [p h m o col paint]

theorem restrict_proper {g : Paint (SE V E)} (p : D.splitNet.Proper g) (b : Bool) :
    D.Legal b (g ∘ D.index b) := by
  intro x e d c h i j m k
  simp only [Function.comp_apply,D.atOld i h,D.atOld j h] at m k
  have ie : G.pad.I (.inl x) (.inl e) := original.mpr i
  have id : G.pad.I (.inl x) (.inl d) := original.mpr j
  exact Sum.inl.inj (Net.Split.inj (@p (.inl (.inl x)) _ _ c
    (Net.Split.image D.crossing ie) (Net.Split.image D.crossing id) m k))

end Network.Subcubic.Cut
end

/-! Kempe paths verify the flexibility condition on a set of pendant
incidences. Split labels ensure distinct leaf ends even when several
cut edges use the same vertex in a shore. -/
noncomputable section
open scoped Classical
namespace Network.Boundary
open Hue
variable {V E : Type} {n : Nat} {G : Net V E} {f : Paint E}
  {x y : V} {a b c d : Hue}

theorem back (h : G.Reach f a b x y)
    (ha : a = c ∨ a = d) (hb : b = c ∨ b = d) : G.Reach f c d y x := by
  obtain ⟨L⟩ := h
  apply L.induction (P := fun z => G.Reach f c d y z → G.Reach f c d y x)
    (fun u => u) _ (Net.Reach.self _ _ _ _ _)
  rintro u v ih ⟨e,j,p⟩ q
  apply ih
  exact q.more ⟨e,j.rev,by grind⟩

theorem tip {z : V} (l : G.Leaf z) (ne : a ≠ b) : G.Tip f a b z := by
  by_cases m : G.Missing f z a
  · exact .inl m
  right
  intro e i k
  apply m
  intro r j h
  rw [l _ _ j i,k] at h
  exact ne (Option.some.inj h.symm)

variable {t : Fin n → V} {edge : Fin n → E}

def atTips (G : Net V E) (edge : Fin n → E) (g : Paint E) (u : Word n) :=
  ∃ f, G.Proper f ∧ (∀ e, f e = none ↔ g e = none) ∧ ∀ i, f (edge i) = some (u i)

theorem leaf_flex (G : Net V E) (g : Paint E) (inj : Function.Injective t)
    (leaves : ∀ i, G.Leaf (t i)) (inc : ∀ i, G.I (t i) (edge i)) :
    Flexible (atTips G edge g) := by
  intro u h
  obtain ⟨f,p,eq,w⟩ := h
  let R : Track n := fun j a i =>
    i ≠ j ∧ u j ≠ a ∧ G.Reach f (u j) a (t j) (t i)
  refine ⟨R,?_,?_⟩
  · rintro j a i k ⟨ij,ne,hi⟩ ⟨kj,_,hk⟩
    have tail := Net.two_tips p hi hk (tip (leaves j) ne) (tip (leaves i) ne)
      (tip (leaves k) ne) (fun he => ij (inj he.symm))
    exact (inj (tail.resolve_left (fun hj => kj (inj hj)))).symm
  intro i a ne
  let P := G.Reach f (u i) a (t i)
  let y := fun j => if P (t j) then swap (u i) a (u j) else u j
  have cl : G.Closed f (u i) a P := Net.reach_closed _ _ _ _ _
  have changed : ∀ j, y j ≠ u j → P (t j) := by
    intro j h
    by_contra no
    exact h (if_neg no)
  refine ⟨y,⟨_,Net.interchange_proper cl p,fun e => Net.interchange_hole.trans (eq e),?_⟩,
    ?_,?_,?_⟩
  · intro j
    by_cases h : P (t j)
    · rw [Net.interchange_in (inc j) h,w,Option.map_some]
      exact congrArg some (if_pos h : y j = _).symm
    rw [Net.interchange_out cl (inc j) h,w]
    exact congrArg some (if_neg h : y j = _).symm
  · have r : P (t i) := Net.Reach.self _ _ _ _ _
    simp [y,r]
  · intro j ji hj
    have move := changed j hj
    have sw : y j = swap (u i) a (u j) := if_pos move
    refine ⟨ji.symm,hj.symm,back move ?_ ?_⟩
    · by_cases h : u j = u i
      · exact .inl h.symm
      right
      have ja : u j = a := Classical.byContradiction fun no => hj (sw.trans (swap_fixed h no))
      rw [sw,ja,swap_right]
    · by_cases h : u j = a
      · exact .inl h.symm
      right
      have ji : u j = u i := Classical.byContradiction fun no => hj (sw.trans (swap_fixed no h))
      rw [sw,ji,swap_left]
  · intro j k ji ki hj hk
    have tail := Net.two_tips p (changed j hj) (changed k hk)
      (tip (leaves i) ne) (tip (leaves j) ne) (tip (leaves k) ne)
      (fun he => ji (inj he.symm))
    exact (inj (tail.resolve_left (fun hi => ki (inj hi)))).symm

end Network.Boundary
end

/-! From partial colorings on the two shores to a single partial coloring,
with the original defect sets inside each shore. -/
noncomputable section
open scoped Classical
open Finset
namespace Network.Subcubic.Cut
open Network.Boundary
variable {V E : Type} [Fintype E] {n : Nat} {G : Subcubic V E} {D : G.Cut n}
  {b : Bool} {f g : Paint E}

theorem Legal.complete (pf : D.Legal b f) (L : List (Fin n)) :
    ∃ g, D.Legal b g ∧ (∀ d, D.Inside b d → g d = f d) ∧ ∀ i ∈ L, g (D.edge i) ≠ none := by
  induction L with
  | nil => exact ⟨f,pf,fun _ _ => rfl,by simp⟩
  | cons i L ih =>
    obtain ⟨g,pg,e,a⟩ := ih
    obtain ⟨h,ph,_,col,off⟩ := pg.fill_one (D.port i)
    refine ⟨h,ph,fun d m => (off _ (fun eq => m.not_port ⟨i,eq.symm⟩)).trans (e d m),?_⟩
    intro k m
    by_cases t : D.edge k = D.edge i
    · rwa [t]
    rw [off _ t]
    exact a k ((List.mem_cons.mp m).resolve_left fun eq => t (congrArg D.edge eq))

def masks (D : G.Cut n) (b : Bool) (f : Paint E) (w : Word n) :=
  ∃ h, D.Legal b h ∧ (∀ d, D.Inside b d → (h d = none ↔ f d = none)) ∧
    ∀ i, h (D.edge i) = some (w i)

theorem Legal.flexible (p : D.Legal b f) :
    ∃ W : Word n → Prop, Flexible W ∧ (∃ w, W w) ∧ ∀ w, W w → D.masks b f w := by
  obtain ⟨g,q,c,h⟩ := p.complete (List.finRange n)
  have t : ∀ i, ∃ a, g (D.edge i) = some a := fun i =>
    Option.ne_none_iff_exists'.mp (h i (by simp))
  choose w hw using t
  refine ⟨_,leaf_flex D.splitNet (D.liftSide b g) (D.independent b)
    (D.leaf b) (D.reaches b),⟨w,_,q.liftSide_proper,fun _ => Iff.rfl,?_⟩,?_⟩
  · intro i
    exact (lifted _ (D.atPoint b i).1 (D.atPoint b i).2).trans (hw i)
  rintro v ⟨s,ps,eq,hv⟩
  refine ⟨_,restrict_proper ps b,?_,hv⟩
  intro d hd
  obtain ⟨x,_,_,i,_⟩ := G.ends d
  have same := eq (D.index b d)
  rw [lifted x i (hd x i),c _ hd] at same
  exact same

/-- Arbitrary partial colorings can be joined, with internal defects
preserved exactly and at most half the cut left blank. -/
theorem glue_any (D : G.Cut n) (p : D.Legal false f) (q : D.Legal true g) :
    ∃ h, G.Proper h ∧
      (∀ e, D.Inside false e → (h e = none ↔ f e = none)) ∧
      (∀ e, D.Inside true e → (h e = none ↔ g e = none)) ∧ 2 * D.blanks h ≤ n := by
  obtain ⟨U,left,one,liftU⟩ := p.flexible
  obtain ⟨W,right,two,liftW⟩ := q.flexible
  obtain ⟨u,v,a,b,le⟩ := align left right one two
  obtain ⟨s,ps,es,hs⟩ := liftU u a
  obtain ⟨t,pt,et,ht⟩ := liftW v b
  refine ⟨_,joined ps pt,?_,?_,?_⟩
  · intro e h
    rw [h.left]
    exact es e h
  · intro e h
    rw [h.right]
    exact et e h
  have sub : (univ.filter fun e => D.Port e ∧ D.combine s t e = none) ⊆
      (diff u v).image D.edge := by
    intro e m
    obtain ⟨_,⟨i,rfl⟩,k⟩ := mem_filter.mp m
    refine mem_image.mpr ⟨i,diff_iff.mpr ?_,rfl⟩
    intro h
    rw [(D.port i).value,hs,ht,h,if_pos rfl] at k
    contradiction
  exact (Nat.mul_le_mul_left 2 ((card_le_card sub).trans card_image_le)).trans le

/-- Bounds and equality criterion for resistance across a cut. -/
theorem half_bound (D : G.Cut n) (M : Catalog E) (p : G.Proper f) (m : G.Optimal M f) :
    D.best false + D.best true ≤ M.cost f ∧
    M.cost f ≤ D.best false + D.best true + n / 2 ∧
    (M.cost f = D.best false + D.best true ↔ D.Compatible) := by
  have l := (D.legal_of false p).lower
  have r := (D.legal_of true p).lower
  have total := D.total M f
  refine ⟨by omega,?_,fun h => D.common_of_min p h.le,?_⟩
  · obtain ⟨s,a,hs⟩ := D.minimum false
    obtain ⟨t,b,ht⟩ := D.minimum true
    obtain ⟨h,ph,x,y,k⟩ := D.glue_any a b
    have lo := m h ph
    rw [D.total M h,D.cost_congr x,D.cost_congr y,hs,ht] at lo
    omega
  rintro ⟨_,a,b⟩
  obtain ⟨h,ph,eq,_⟩ := a.join b M
  have := m h ph
  omega

#print axioms glue_any
#print axioms half_bound
end Network.Subcubic.Cut
end

noncomputable section
open scoped Classical
namespace CubicPacking
open SimpleGraph Network Proof

/-- A cut of size k raises the sum of the two shore resistances by at
most floor(k/2). It adds nothing exactly when the shores have a common word. -/
theorem cut_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (bound : ∀ x, G.degree x ≤ 3) {n : Nat}
    (D : (model G bound).Cut n) :
    D.best false + D.best true ≤ resistance G ∧
    resistance G ≤ D.best false + D.best true + n / 2 ∧
    (resistance G = D.best false + D.best true ↔ D.Compatible) := by
  obtain ⟨f,p,c⟩ := exists_after G ∅
  let g := digit.symm ∘ f
  have eq : digit ∘ g = f := funext fun e => digit.apply_symm_apply (f e)
  have h : Count G (digit ∘ g) = afterDeleting G ∅ := by rwa [eq]
  have legal : Partial G f := fun _ _ a => p a (by simp) (by simp)
  have pg := (proper G bound g).mp (eq.symm ▸ legal)
  have ans := D.half_bound (allOf G.edgeSet) pg (off G bound h).optimal
  rw [←count G g,h] at ans
  exact ans

#print axioms cut_bound
end CubicPacking
end

/-! A version stated with only the Mathlib graph, a vertex set
and ordinary edge colors. No numbering of the cut is required. -/
noncomputable section
open scoped Classical
open Finset
namespace CubicPacking
open SimpleGraph Network Proof

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (bound : ∀ x, G.degree x ≤ 3) (U : Set V)

def across (U : Set V) : Finset G.edgeSet :=
  univ.filter fun e => (∃ x : V, x ∈ (e : Sym2 V) ∧ x ∈ U) ∧
                        ∃ y : V, y ∈ (e : Sym2 V) ∧ y ∉ U

include bound in
theorem enumerate_cut :
    ∃ D : (model G bound).Cut (across G U).card, ∀ e, D.Port e ↔ e ∈ across G U := by
  let S := across G U
  let π : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let f := fun i => (π i).val
  let z : V → Bool := fun v => decide (v ∈ U)
  have range (e) : (∃ i, f i = e) ↔ e ∈ S := by
    constructor
    · rintro ⟨i,rfl⟩
      exact (π i).property
    intro h
    exact ⟨π.symm ⟨e,h⟩,congrArg Subtype.val (π.apply_symm_apply ⟨e,h⟩)⟩
  refine ⟨⟨z,f,fun _ _ e => π.injective (Subtype.ext e),?_⟩,range⟩
  intro e
  rw [range e]
  simp only [S,across,mem_filter,mem_univ,true_and,incident,z]
  constructor
  · rintro ⟨⟨x,hx,t⟩,⟨y,hy,s⟩⟩ b
    cases b
    · exact ⟨y,hy,by simp [s]⟩
    exact ⟨x,hx,by simp [t]⟩
  intro h
  obtain ⟨x,hx,t⟩ := h true
  obtain ⟨y,hy,s⟩ := h false
  exact ⟨⟨x,hx,by simpa using t⟩,⟨y,hy,by simpa using s⟩⟩

include bound in
/-- Preserve exactly the blanks off the cut and leave at most half the
cut edges blank, for any proper partial coloring away from the cut. -/
theorem glue_masks (f : G.edgeSet → Fin 4) (p : PartialAway G (↑(across G U)) f) :
    ∃ g, Partial G g ∧ (∀ e, e ∉ across G U → (g e = 3 ↔ f e = 3)) ∧
     2 * ((across G U).filter fun e => g e = 3).card ≤ (across G U).card ∧
     Count G g ≤ Count G f + (across G U).card / 2 := by
  obtain ⟨D,range⟩ := enumerate_cut G bound U
  let t := digit.symm ∘ f
  have eq : digit ∘ t = f := funext fun e => digit.apply_symm_apply (f e)
  have pp := properAway G bound (↑(across G U)) t (eq.symm ▸ p)
  let s := fun e => if D.Port e then none else t e
  have ps (b) : D.Legal b s := by
    intro x e d c _ i j a l
    by_cases h : D.Port e
    · simp [s,h] at a
    by_cases k : D.Port d
    · simp [s,k] at l
    exact pp i j (fun z => h ((range _).mpr z)) (fun z => k ((range _).mpr z))
      ((if_neg h : s e = t e).symm.trans a) ((if_neg k : s d = t d).symm.trans l)
  obtain ⟨w,q,x,y,counting⟩ := D.glue_any (ps false) (ps true)
  have same (e) (he : ¬D.Port e) : w e = none ↔ t e = none := by
    have es : s e = t e := if_neg he
    rcases (D.exhaust e).resolve_left he with a|a
    · rw [←es]; exact x e a
    rw [←es]; exact y e a
  refine ⟨_,(proper G bound w).mpr q,?_,?_,?_⟩
  · intro e he
    rw [←eq]
    simp only [Function.comp_apply,blank]
    exact same _ (fun m => he ((range _).mp m))
  · have sets : ((across G U).filter fun e => (digit ∘ w) e = 3) =
        (univ.filter fun e => D.Port e ∧ w e = none) := by
      ext e
      simp only [mem_filter,mem_univ,true_and,range,Function.comp_apply,blank]
    rw [sets]
    exact counting
  · have left := D.cost_congr (f := t) (g := w) (b := false) (fun e h => same e h.not_port)
    have right := D.cost_congr (f := t) (g := w) (b := true) (fun e h => same e h.not_port)
    rw [←eq,count,count,D.total _ w,D.total _ t,left,right]
    omega

include bound in
/-- Removing all edges across a vertex bipartition drops resistance
by at most half their number, rounded down. -/
theorem resistance_cut :
    resistance G ≤ afterDeleting G (↑(across G U)) + (across G U).card / 2 := by
  obtain ⟨f,p,c⟩ := exists_after G (↑(across G U))
  obtain ⟨g,q,_,_,k⟩ := glue_masks G bound U f p
  rw [c] at k
  exact (le_after G ∅ g (fun _ _ a _ _ => q a)).trans k

#print axioms glue_masks
#print axioms resistance_cut
end CubicPacking
end
