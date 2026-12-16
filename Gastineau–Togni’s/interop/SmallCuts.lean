import MathlibPacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The resistance of two- and three-edge cuts

The crossing edges are numbered. They may share endpoints. A shore
coloring assigns values to the old labels, testing incidences just on
the named side. Thus a cut edge behaves as a separate pendant edge on
each side. Only blanks on internal edges contribute to the shore cost.
-/

noncomputable section
open scoped Classical
open Finset
namespace Network.Subcubic
variable {V E : Type}

/-- A vertex bipartition with an enumeration of exactly the crossing edges. -/
structure Cut (G : Subcubic V E) (n : Nat) where
  side : V → Bool
  edge : Fin n → E
  inj : Function.Injective edge
  across : ∀ e, (∃ i, edge i = e) ↔ ∀ b, ∃ x, e ∈ G.row x ∧ side x = b

namespace Cut
variable {n : Nat} {G : Subcubic V E} (D : G.Cut n)

def Port (e : E) := ∃ i, D.edge i = e
def Inside (b : Bool) (e : E) := ∀ x, e ∈ G.row x → D.side x = b
def Legal (b : Bool) (f : Paint E) :=
  ∀ ⦃x e d a⦄, D.side x = b → e ∈ G.row x → d ∈ G.row x →
    f e = some a → f d = some a → e = d

variable {D} {b : Bool} {x y : V} {e d : E} {f : Paint E}

theorem Port.end_at (h : D.Port e) (b : Bool) : ∃ x, e ∈ G.row x ∧ D.side x = b :=
  (D.across e).mp h b

theorem Port.unique (h : D.Port e) (i : e ∈ G.row x) (j : e ∈ G.row y)
    (q : D.side x = D.side y) : x = y := by
  obtain ⟨w,m,t⟩ := h.end_at (!D.side x)
  obtain ⟨u,v,_,_,_,all⟩ := G.ends e
  have ne : D.side w ≠ D.side x := by rw [t]; cases D.side x <;> decide
  have := all x i
  have := all y j
  have := all w m
  grind

theorem port (D : G.Cut n) (i : Fin n) : D.Port (D.edge i) := ⟨i,rfl⟩

theorem Inside.not_port (a : D.Inside b e) : ¬D.Port e := by
  intro h
  obtain ⟨y,i,j⟩ := h.end_at (!b)
  have := (a y i).symm.trans j
  cases b <;> contradiction

theorem classify (D : G.Cut n) (i : e ∈ G.row x) : D.Port e ∨ D.Inside (D.side x) e := by
  by_cases p : D.Port e
  · exact .inl p
  right
  intro y j
  by_contra q
  apply p
  apply (D.across e).mpr
  intro b
  by_cases k : D.side x = b
  · exact ⟨x,i,k⟩
  exact ⟨y,j,by cases b <;> cases h : D.side x <;> cases g : D.side y <;> grind⟩

theorem exhaust (D : G.Cut n) (e : E) :
    D.Port e ∨ D.Inside false e ∨ D.Inside true e := by
  obtain ⟨x,_,_,i,_⟩ := G.ends e
  rcases D.classify i with h|h
  · exact .inl h
  right
  cases t : D.side x
  · exact .inl (t ▸ h)
  exact .inr (t ▸ h)

theorem Inside.unique (a : D.Inside b e) {c : Bool} (p : D.Inside c e) : b = c := by
  obtain ⟨x,_,_,i,_⟩ := G.ends e
  exact (a x i).symm.trans (p x i)

variable [Fintype E]

def cost (D : G.Cut n) (b : Bool) (f : Paint E) :=
  (univ.filter fun e => D.Inside b e ∧ f e = none).card

def blanks (D : G.Cut n) (f : Paint E) :=
  (univ.filter fun e => D.Port e ∧ f e = none).card

theorem total (D : G.Cut n) (M : Catalog E) (f : Paint E) :
    M.cost f = D.cost false f + D.cost true f + D.blanks f := by
  let L := univ.filter fun e => D.Inside false e ∧ f e = none
  let R := univ.filter fun e => D.Inside true e ∧ f e = none
  let B := univ.filter fun e => D.Port e ∧ f e = none
  have dl : Disjoint L R := disjoint_left.mpr fun e i j =>
    Bool.false_ne_true ((mem_filter.mp i).2.1.unique (mem_filter.mp j).2.1)
  have dd : Disjoint (L ∪ R) B := by
    apply disjoint_left.mpr
    intro e i j
    rcases mem_union.mp i with a|a
    · exact (mem_filter.mp a).2.1.not_port (mem_filter.mp j).2.1
    exact (mem_filter.mp a).2.1.not_port (mem_filter.mp j).2.1
  have eq : (M.blanks f).toFinset = (L ∪ R) ∪ B := by
    ext e
    simp only [L,R,B,List.mem_toFinset,M.blank,mem_union,mem_filter,mem_univ,true_and]
    have := D.exhaust e
    tauto
  unfold Catalog.cost
  rw [← List.toFinset_card_of_nodup (M.nodup_blanks f),eq,card_union_of_disjoint dd,
    card_union_of_disjoint dl]
  rfl

theorem cost_congr (D : G.Cut n) {g : Paint E}
    (p : ∀ e, D.Inside b e → (g e = none ↔ f e = none)) : D.cost b g = D.cost b f := by
  unfold cost
  congr 1
  ext e
  simp only [mem_filter,mem_univ,true_and]
  exact and_congr_right (p e)

def best (D : G.Cut n) (b : Bool) : Nat :=
  Nat.find (show ∃ k, ∃ f, D.Legal b f ∧ D.cost b f = k from
    ⟨_,fun _ => none,fun _ _ _ _ _ _ _ h => by contradiction,rfl⟩)

theorem minimum (D : G.Cut n) (b : Bool) :
    ∃ f, D.Legal b f ∧ D.cost b f = D.best b := by
  unfold best
  exact Nat.find_spec (show ∃ k, ∃ f, D.Legal b f ∧ D.cost b f = k from
    ⟨_,fun _ => none,fun _ _ _ _ _ _ _ h => by contradiction,rfl⟩)

theorem Legal.lower (p : D.Legal b f) : D.best b ≤ D.cost b f := by
  unfold best
  exact Nat.find_min' _ ⟨f,p,rfl⟩

/-- The attainable ordered words on the labeled cut edges. -/
def Allows (D : G.Cut n) (b : Bool) (w : Fin n → Hue) :=
  ∃ f, D.Legal b f ∧ D.cost b f = D.best b ∧ ∀ i, f (D.edge i) = some (w i)

def Compatible (D : G.Cut n) := ∃ w, D.Allows false w ∧ D.Allows true w

theorem Legal.fill_one (pf : D.Legal b f) (port : D.Port e) :
    ∃ g, D.Legal b g ∧ D.cost b g = D.cost b f ∧ g e ≠ none ∧ ∀ d, d ≠ e → g d = f d := by
  obtain ⟨x,i,hx⟩ := port.end_at b
  obtain ⟨a,ha⟩ := Bridge.free f i
  let g := Net.put f e (some a)
  have atE : g e = some a := Net.put_at _ _ _
  have off : ∀ d, d ≠ e → g d = f d := fun _ ne => Net.put_off ne _ _
  refine ⟨g,?_,D.cost_congr (fun d m => by
    rw [off d (fun eq => m.not_port (eq.symm ▸ port))]),by simp [atE],off⟩
  intro y u v c hy j k l r
  by_cases ue : u = e
  · subst u
    have xy := port.unique i j (hx.trans hy.symm)
    subst y
    by_cases ve : v = e
    · exact ve.symm
    exact False.elim (ha v k ve ((off _ ve).symm.trans (r.trans (l.symm.trans atE))))
  by_cases ve : v = e
  · subst v
    have xy := port.unique i k (hx.trans hy.symm)
    subst y
    exact False.elim (ha u j ue ((off _ ue).symm.trans (l.trans (r.symm.trans atE))))
  exact pf hy j k ((off _ ue).symm.trans l) ((off _ ve).symm.trans r)

theorem Legal.fill (pf : D.Legal b f) (L : List (Fin n)) :
    ∃ g, D.Legal b g ∧ D.cost b g = D.cost b f ∧ ∀ i ∈ L, g (D.edge i) ≠ none := by
  induction L with
  | nil => exact ⟨f,pf,rfl,by simp⟩
  | cons i L ih =>
    obtain ⟨g,pg,e,a⟩ := ih
    obtain ⟨h,ph,j,col,off⟩ := pg.fill_one (D.port i)
    refine ⟨h,ph,j.trans e,?_⟩
    intro k m
    by_cases t : D.edge k = D.edge i
    · rwa [t]
    rw [off _ t]
    exact a k ((List.mem_cons.mp m).resolve_left fun eq => t (congrArg D.edge eq))

theorem exists_word (D : G.Cut n) (b : Bool) : ∃ w, D.Allows b w := by
  obtain ⟨f,p,m⟩ := D.minimum b
  obtain ⟨g,q,c,h⟩ := p.fill (List.finRange n)
  have t : ∀ i, ∃ a, g (D.edge i) = some a := fun i =>
    Option.ne_none_iff_exists'.mp (h i (by simp))
  choose w hw using t
  exact ⟨w,g,q,c.trans m,hw⟩

end Cut
end Network.Subcubic
end

noncomputable section
open scoped Classical
open Finset
namespace Network.Subcubic.Cut
variable {V E : Type} {n : Nat} {G : Subcubic V E} {D : G.Cut n}
  {b : Bool} {x : V} {e d : E} {f g : Paint E} {u v : Fin n → Hue}

def combine (D : G.Cut n) (f g : Paint E) : Paint E := fun e =>
  if D.Inside false e then f e else if D.Inside true e then g e
  else if f e = g e then f e else none

theorem Inside.left (i : D.Inside false e) : D.combine f g e = f e :=
  if_pos i

theorem Inside.right (i : D.Inside true e) : D.combine f g e = g e := by
  have ne : ¬D.Inside false e := fun j => Bool.false_ne_true (j.unique i)
  simp [combine,ne,i]

theorem Port.value (p : D.Port e) : D.combine f g e = if f e = g e then f e else none := by
  have a (b) : ¬D.Inside b e := fun i => i.not_port p
  simp [combine,a]

theorem combine_at {a : Hue} (i : e ∈ G.row x) (h : D.combine f g e = some a) :
    (if D.side x then g e else f e) = some a := by
  rcases D.classify i with p | p
  · rw [p.value] at h
    split at h
    next eq => simp [←eq,h]
    contradiction
  cases k : D.side x
  · rw [k] at p
    exact (Inside.left p).symm.trans h
  · rw [k] at p
    exact (Inside.right p).symm.trans h

theorem joined (p : D.Legal false f) (q : D.Legal true g) : G.Proper (D.combine f g) := by
  intro x e d a i j he hd
  have l := combine_at i he
  have r := combine_at j hd
  cases u : D.side x
  · rw [u] at l r
    exact p u i j l r
  · rw [u] at l r
    exact q u i j l r

variable [Fintype E]

theorem lower_away (D : G.Cut n) (b : Bool) (p : G.ProperAway D.Port f) :
    D.best b ≤ D.cost b f := by
  let r := fun e => if D.Port e then none else f e
  have pf : D.Legal b r := by
    intro x e d a _ i j m k
    unfold r at m k
    split at m
    · contradiction
    split at k
    · contradiction
    exact p i j (by assumption) (by assumption) m k
  rw [←D.cost_congr (f := f) (g := r) (b := b)
      (fun e t => by simp [r,t.not_port])]
  exact pf.lower

omit [Fintype E] in
theorem legal_of (D : G.Cut n) (b : Bool) (p : G.Proper f) : D.Legal b f :=
  fun _ _ _ _ _ i j h m => p i j h m

theorem common_of_min (D : G.Cut n) {M : Catalog E} (p : G.Proper f)
    (m : M.cost f ≤ D.best false + D.best true) : D.Compatible := by
  have a := (D.legal_of false p).lower
  have b := (D.legal_of true p).lower
  have := D.total M f
  have h : ∀ i, ∃ t, f (D.edge i) = some t := by
    intro i
    cases eq : f (D.edge i) with
    | some t => exact ⟨t,rfl⟩
    | none =>
      have : 0 < D.blanks f := card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,D.port i,eq⟩⟩
      omega
  choose w hw using h
  exact ⟨w,⟨f,D.legal_of false p,by omega,hw⟩,⟨f,D.legal_of true p,by omega,hw⟩⟩

theorem assemble (l : D.Allows false u) (r : D.Allows true v) :
    ∃ h, G.Proper h ∧ D.cost false h = D.best false ∧ D.cost true h = D.best true ∧
      ∀ i, u i = v i → h (D.edge i) = some (u i) := by
  obtain ⟨f,p,hf,c⟩ := l
  obtain ⟨g,q,hg,d⟩ := r
  refine ⟨_,joined p q,?_,?_,?_⟩
  · exact (D.cost_congr (fun _ a => by rw [a.left])).trans hf
  · exact (D.cost_congr (fun _ a => by rw [a.right])).trans hg
  intro i eq
  rw [(D.port i).value,c,d,eq,if_pos rfl]

theorem Allows.join (l : D.Allows false u) (r : D.Allows true u) (M : Catalog E) :
    ∃ h, G.Proper h ∧ M.cost h = D.best false + D.best true ∧ G.OffOptimal D.Port M h ∧
      ∀ i, h (D.edge i) = some (u i) := by
  obtain ⟨h,ph,a,b,c⟩ := assemble l r
  have no : D.blanks h = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e m
    obtain ⟨_,⟨i,rfl⟩,k⟩ := mem_filter.mp m
    rw [c i rfl] at k
    contradiction
  have cost : M.cost h = D.best false + D.best true := by rw [D.total,a,b,no,Nat.add_zero]
  refine ⟨h,ph,cost,?_,fun i => c i rfl⟩
  intro g p
  have := D.lower_away false p
  have := D.lower_away true p
  have := D.total M g
  omega

theorem Allows.except_one (l : D.Allows false u) (r : D.Allows true v)
    (i : Fin n) (same : ∀ j, j ≠ i → u j = v j) (M : Catalog E) :
    ∃ h, G.Proper h ∧ M.cost h ≤ D.best false + D.best true + 1 := by
  obtain ⟨h,ph,a,b,c⟩ := assemble l r
  have sub : (univ.filter fun e => D.Port e ∧ h e = none) ⊆ {D.edge i} := by
    intro e m
    obtain ⟨_,⟨j,rfl⟩,k⟩ := mem_filter.mp m
    by_cases t : j = i
    · simp [t]
    rw [c j (same j t)] at k
    contradiction
  have count : D.blanks h ≤ 1 := (card_le_card sub).trans (by simp)
  exact ⟨h,ph,by rw [D.total,a,b]; omega⟩

end Network.Subcubic.Cut
end

/-! A constant word on three ports can be changed. Delete the port
labels temporarily. The three endpoints are distinct tips of the
two-color graph, so they cannot all lie in one component. -/

noncomputable section
open scoped Classical
open Finset
namespace Network.Subcubic.Cut
open Hue
variable {V E : Type} {G : Subcubic V E} {b : Bool} {x : V} {e : E}
  {D : G.Cut 3} {f : Paint E}

def position (D : G.Cut 3) (b : Bool) (i : Fin 3) :=
  Classical.choose ((D.port i).end_at b)

theorem at_position (D : G.Cut 3) (b : Bool) (i : Fin 3) :
    D.edge i ∈ G.row (D.position b i) ∧ D.side (D.position b i) = b :=
  Classical.choose_spec ((D.port i).end_at b)

def internal (D : G.Cut 3) (b : Bool) (f : Paint E) : Paint (Label V E) :=
  Sum.elim (fun e => if D.Inside b e then f e else none) (fun _ => none)

theorem internal_value (i : e ∈ G.row x) (s : D.side x = b) (h : ¬D.Port e) :
    D.internal b f (.inl e) = f e := by
  have a := (D.classify i).resolve_left h
  rw [s] at a
  exact if_pos a

theorem Legal.pad (p : D.Legal b f) : G.pad.Proper (D.internal b f) := by
  intro u a d c i j m k
  cases a with
  | inr => contradiction
  | inl e =>
    cases d with
    | inr => contradiction
    | inl r =>
      obtain ⟨x,rfl,ix⟩ := on_old i
      simp only [internal,Sum.elim_inl] at m k
      split at m
      next h =>
        split at k
        · exact congrArg Sum.inl (p (h _ ix) ix (original.mp j) m k)
        contradiction
      contradiction

theorem Legal.tip {a : Hue} (p : D.Legal b f) (col : ∀ i, f (D.edge i) = some a)
    (c : Hue) (i : Fin 3) :
    G.pad.Tip (D.internal b f) a c (.inl (D.position b i)) := by
  left
  intro e h eq
  cases e with
  | inr => contradiction
  | inl d =>
    change (if D.Inside b d then f d else none) = some a at eq
    split at eq
    next t =>
      have w := D.at_position b i
      have h := p w.2 w.1 (original.mp h) (col i) eq
      exact t.not_port ⟨_,h⟩
    contradiction

variable [Fintype E]

theorem different (D : G.Cut 3) (b : Bool) :
    ∃ w, D.Allows b w ∧ ¬(w 0 = w 1 ∧ w 1 = w 2) := by
  obtain ⟨u,h⟩ := D.exists_word b
  by_cases eq : u 0 = u 1 ∧ u 1 = u 2
  · obtain ⟨f,p,m,k⟩ := h
    let a := u 0
    obtain ⟨c,ac⟩ := Net.Family.another a
    have col (i : Fin 3) : f (D.edge i) = some a := by
      rw [k]
      have hh : i = 0 ∨ i = 1 ∨ i = 2 := (by revert i; decide)
      unfold a
      rcases hh with rfl|rfl|rfl <;> simp [eq.1,eq.2]
    let z := D.position b
    have inj : Function.Injective z := by
      intro i j e
      have h : D.edge j ∈ G.row (z i) := by rw [e]; exact (D.at_position b j).1
      exact D.inj (p (D.at_position b i).2 (D.at_position b i).1 h (col i) (col j))
    let t := D.internal b f
    let P := G.pad.Reach t a c (.inl (z 0))
    have cl : G.pad.Closed t a c P := Net.reach_closed _ _ _ _ _
    have start : P (.inl (z 0)) := Net.Reach.self _ _ _ _ _
    have miss : ¬(P (.inl (z 1)) ∧ P (.inl (z 2))) := by
      rintro ⟨v,w⟩
      have bad := Net.two_tips p.pad v w (p.tip col c 0) (p.tip col c 1) (p.tip col c 2)
        (fun e => (by decide : (0 : Fin 3) ≠ 1) (inj (Sum.inl.inj e)))
      rcases bad with e|e
      · exact (by decide : (2 : Fin 3) ≠ 0) (inj (Sum.inl.inj e))
      exact (by decide : (2 : Fin 3) ≠ 1) (inj (Sum.inl.inj e))
    let change := fun (x : V) => if P (.inl x) then swap a c else id
    have mono (x : V) : Function.Injective (change x) := by
      unfold change
      split
      · exact swap_inj a c
      exact Function.injective_id
    let out : Paint E := fun e => if h : D.Port e then some (change (z h.choose) a)
      else G.pad.interchange t a c P (.inl e)
    let w := fun i => change (z i) a
    have atPort (i) : out (D.edge i) = some (w i) := by
      have q : (D.port i).choose = i := D.inj (D.port i).choose_spec
      simp only [out,dif_pos (D.port i),q,w]
    have agrees (x : V) (hx : D.side x = b) (e : E) (ix : e ∈ G.row x) :
        out e = (f e).map (change x) := by
      by_cases port : D.Port e
      · obtain ⟨i,rfl⟩ := port
        have s := D.at_position b i
        have pos : x = z i := (D.port i).unique ix s.1 (hx.trans s.2.symm)
        rw [pos,atPort,col]
        rfl
      have h : t (.inl e) = f e := internal_value ix hx port
      have j : G.pad.I (.inl x) (.inl e) := original.mpr ix
      simp only [out,dif_neg port,change]
      split
      next r => rw [Net.interchange_in j r,h]
      next r => rw [Net.interchange_out cl j r,h]; simp
    have newp : D.Legal b out := by
      intro x e d l hx i j ce cd
      rw [agrees x hx e i] at ce
      rw [agrees x hx d j] at cd
      obtain ⟨r,u,hr⟩ := Option.map_eq_some_iff.mp ce
      obtain ⟨s,v,hs⟩ := Option.map_eq_some_iff.mp cd
      exact p hx i j u (v.trans (congrArg some (mono x (hs.trans hr.symm))))
    have cost : D.cost b out = D.cost b f := by
      apply D.cost_congr
      intro e he
      obtain ⟨x,_,_,i,_⟩ := G.ends e
      rw [agrees x (he x i) e i]
      simp
    refine ⟨w,⟨out,newp,cost.trans m,atPort⟩,?_⟩
    have c0 : w 0 = c := by simp [w,change,start]
    have used (i) (h : w i = c) : P (.inl (z i)) := by
      by_contra no
      exact ac (by simpa [w,change,no] using h)
    intro he
    exact miss ⟨used 1 (he.1.symm.trans c0),used 2 (he.2.symm.trans (he.1.symm.trans c0))⟩
  exact ⟨u,h,eq⟩

end Network.Subcubic.Cut
end

noncomputable section
open scoped Classical
open Finset
namespace Network.Subcubic.Cut
variable {V E : Type} [Fintype E] {n : Nat} {G : Subcubic V E}
  {D : G.Cut n} {b : Bool} {u v : Fin n → Hue}

theorem Allows.swap (p : D.Allows b u) (a c : Hue) :
    D.Allows b (fun i => Hue.swap a c (u i)) := by
  obtain ⟨f,p,m,h⟩ := p
  let g : Paint E := fun e => (f e).map (Hue.swap a c)
  refine ⟨g,?_,(D.cost_congr (fun _ _ => by simp [g])).trans m,?_⟩
  · intro x e d t hx i j w z
    obtain ⟨r,m,er⟩ := Option.map_eq_some_iff.mp w
    obtain ⟨s,n,es⟩ := Option.map_eq_some_iff.mp z
    exact p hx i j m (n.trans (congrArg some (Hue.swap_inj a c (es.trans er.symm))))
  intro i
  simp [g,h]

theorem Allows.align (p : D.Allows b v) (i j : Fin n) {x y : Hue}
    (nd : v i ≠ v j) (ne : x ≠ y) :
    ∃ w, D.Allows b w ∧ w i = x ∧ w j = y := by
  let t := Hue.swap (v i) x
  have same : t (v i) = x := Hue.swap_left _ _
  have diff : x ≠ t (v j) := fun h => nd (Hue.swap_inj _ _ (same.trans h))
  refine ⟨_,(p.swap (v i) x).swap (t (v j)) y,?_,?_⟩
  · change Hue.swap (t (v j)) y (t (v i)) = x
    rw [same,Hue.swap_fixed diff ne]
  exact Hue.swap_left _ _

def Almost (D : G.Cut n) := ∃ u v, D.Allows false u ∧ D.Allows true v ∧
  ∃ i, ∀ j, j ≠ i → u j = v j

theorem two (D : G.Cut 2) : D.Almost := by
  obtain ⟨u,p⟩ := D.exists_word false
  obtain ⟨v,q⟩ := D.exists_word true
  refine ⟨u,_,p,q.swap (v 0) (u 0),1,?_⟩
  intro j ne
  have : j = 0 := by omega
  rw [this,Hue.swap_left]

theorem three (D : G.Cut 3) : D.Almost := by
  obtain ⟨u,p,ne⟩ := D.different false
  obtain ⟨v,q,diff⟩ := D.different true
  have pairs : (u 0 ≠ u 1 ∧ v 0 ≠ v 1) ∨ (u 0 ≠ u 2 ∧ v 0 ≠ v 2) ∨
      (u 1 ≠ u 2 ∧ v 1 ≠ v 2) := by grind
  rcases pairs with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · obtain ⟨w,t,i,j⟩ := q.align 0 1 b a
    refine ⟨u,w,p,t,2,?_⟩
    intro k h
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> symm <;> assumption
  · obtain ⟨w,t,i,j⟩ := q.align 0 2 b a
    refine ⟨u,w,p,t,1,?_⟩
    intro k h
    rcases (show k = 0 ∨ k = 2 by omega) with rfl|rfl <;> symm <;> assumption
  obtain ⟨w,t,i,j⟩ := q.align 1 2 b a
  refine ⟨u,w,p,t,0,?_⟩
  intro k h
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl <;> symm <;> assumption

/-- The precise cost of a cut of size two or three. -/
theorem formula (D : G.Cut n) (size : n = 2 ∨ n = 3) (M : Catalog E)
    {f : Paint E} (p : G.Proper f) (m : G.Optimal M f) :
    M.cost f = D.best false + D.best true + if D.Compatible then 0 else 1 := by
  have l := (D.legal_of false p).lower
  have r := (D.legal_of true p).lower
  have total := D.total M f
  split
  next yes =>
    obtain ⟨u,a,b⟩ := yes
    obtain ⟨g,pg,c,_⟩ := a.join b M
    have := m g pg
    omega
  next no =>
    have strict : ¬ M.cost f ≤ D.best false + D.best true :=
      fun h => no (D.common_of_min p h)
    have matchable : D.Almost := by
      rcases size with rfl|rfl
      · exact D.two
      exact D.three
    obtain ⟨u,v,a,b,i,good⟩ := matchable
    obtain ⟨g,pg,le⟩ := a.except_one b i good M
    have := m g pg
    omega

/-- Every common ordered word is realized at optimum with ordinary edges
at the cut and at all adjacent edges. This holds for any nonempty cut. -/
theorem realize (D : G.Cut n) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (pos : 0 < n) (u : Fin n → Hue)
    (a : D.Allows false u) (b : D.Allows true u) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧
      M.cost g = D.best false + D.best true ∧ G.Protected D.Port g ∧
      ∀ i, g (D.edge i) = some (u i) := by
  obtain ⟨h,p,c,opt,word⟩ := a.join b M
  have any : ∃ e, D.Port e := ⟨_,D.port ⟨0,pos⟩⟩
  have sel : G.Assigned D.Port (fun _ => False) := fun _ h => False.elim h
  obtain ⟨g,q,full,m,keep,free,_⟩ := fixed_with_roots N M conn any sel p opt
  have eq : M.cost g = M.cost h := Nat.le_antisymm (m h p) (opt.optimal g q.1)
  exact ⟨g,q,full,m,eq.trans c,free,fun i => (keep _ (D.port i)).trans (word i)⟩


/-- If there is no common word, one can attain the minimum by leaving
one crossing edge blank and using minimum colorings on both shores. -/
theorem one_blank (D : G.Cut n) (size : n = 2 ∨ n = 3) (M : Catalog E)
    (no : ¬D.Compatible) :
    ∃ h, G.Proper h ∧ G.Optimal M h ∧ D.cost false h = D.best false ∧
      D.cost true h = D.best true ∧ D.blanks h = 1 := by
  have matchable : D.Almost := by
    rcases size with rfl|rfl
    · exact D.two
    exact D.three
  obtain ⟨u,v,a,b,i,good⟩ := matchable
  obtain ⟨h,p,l,r,t⟩ := assemble a b
  have sub : (univ.filter fun e => D.Port e ∧ h e = none) ⊆ {D.edge i} := by
    intro e m
    obtain ⟨_,⟨j,rfl⟩,k⟩ := mem_filter.mp m
    by_cases w : j = i
    · simp [w]
    rw [t j (good j w)] at k
    contradiction
  have count : D.blanks h ≤ 1 := (card_le_card sub).trans (by simp)
  have eq := D.total M h
  have strict (g) (q : G.Proper g) : ¬M.cost g ≤ D.best false + D.best true :=
    fun m => no (D.common_of_min q m)
  have := strict h p
  refine ⟨h,p,?_,l,r,by omega⟩
  intro g q
  have := strict g q
  omega

#print axioms one_blank
#print axioms formula
#print axioms realize
end Network.Subcubic.Cut
end

noncomputable section
open scoped Classical
namespace CubicPacking
open SimpleGraph Network Proof

/-- The cut formula in the standard graph model, using the original
edge labels for each local cost. -/
theorem small_cut {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (bound : ∀ x, G.degree x ≤ 3) {n : Nat}
    (D : (model G bound).Cut n) (size : n = 2 ∨ n = 3) :
    resistance G = D.best false + D.best true + if D.Compatible then 0 else 1 := by
  obtain ⟨f,p,c⟩ := exists_after G ∅
  let g := digit.symm ∘ f
  have eq : digit ∘ g = f := funext fun e => digit.apply_symm_apply (f e)
  have h : Count G (digit ∘ g) = afterDeleting G ∅ := by rwa [eq]
  have legal : Partial G f := fun _ _ a => p a (by simp) (by simp)
  have pg := (proper G bound g).mp (eq.symm ▸ legal)
  have ans := D.formula size (allOf G.edgeSet) pg (off G bound h).optimal
  rw [←count G g,h] at ans
  exact ans

#print axioms small_cut
end CubicPacking
end
