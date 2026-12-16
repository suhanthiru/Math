import Network.Chart

/-! Finite cubic graphs described by a list. An injection preserving
the listed edges is automatically an isomorphism onto the whole live
graph if it is connected and the list gives three neighbors everywhere. -/
namespace Packing.Local

/-- Scan the edge list once instead of testing every possible neighbor.
Only increasing pairs can equal edge i j. -/
def neighborAt (i : Nat) (e : Edge) : Option Nat :=
  if e.1 == i && decide (i ≤ e.2) then some e.2
  else if e.2 == i && decide (e.1 < i) then some e.1 else none

theorem scan_edge {i j : Nat} {e : Edge} : neighborAt i e = some j ↔ edge i j = e := by
  rcases e with ⟨x,y⟩
  simp only [neighborAt,edge,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  grind

private def distinct : List Nat → List Nat
  | [] => []
  | i :: is => if is.contains i then distinct is else i :: distinct is

private theorem distinct_mem {i : Nat} {l : List Nat} : i ∈ distinct l ↔ i ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons j t ih =>
    rw [distinct]
    split
    · rename_i h
      have m : j ∈ t := List.contains_iff_mem.mp h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (fun h => h.symm ▸ m) id⟩
    · simp only [List.mem_cons,ih]

private theorem distinct_nd (l : List Nat) : (distinct l).Nodup := by
  induction l with
  | nil => simp [distinct]
  | cons j t ih =>
    rw [distinct]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun h' => h (List.contains_iff_mem.mpr (distinct_mem.mp h')),ih⟩

def nbrs (n : Nat) (g : Graph) (i : Nat) : List Nat :=
  distinct ((g.filterMap (neighborAt i)).filter (· < n))

def fullAt (n : Nat) (g : Graph) (i : Nat) : Bool := (nbrs n g i).length == 3
def full (n : Nat) (g : Graph) : Bool := (List.range n).all (fullAt n g)

variable {i j n : Nat} {g : Graph}

@[simp] theorem neighbor : j ∈ nbrs n g i ↔ j < n ∧ edge i j ∈ g := by
  simp [nbrs,distinct_mem,List.mem_filterMap,scan_edge,and_comm]

theorem nbrs_nd : (nbrs n g i).Nodup := distinct_nd _

theorem three (h : fullAt n g i = true) :
    ∃ a b c, a ∈ nbrs n g i ∧ b ∈ nbrs n g i ∧ c ∈ nbrs n g i ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have nd : (nbrs n g i).Nodup := nbrs_nd
  have len : (nbrs n g i).length = 3 := beq_iff_eq.mp h
  generalize nbrs n g i = l at nd len ⊢
  match l with
  | [a,b,c] =>
    simp at nd
    exact ⟨a,b,c,by simp,by simp,by simp,nd.1.1,nd.1.2,nd.2⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

theorem fullP : full 10 P = true := by decide +kernel
theorem fullT : full 12 T = true := by decide +kernel

end Packing.Local

namespace Network.Net
open Packing.Local
variable {V E : Type} (G : Net V E)

structure Model (n : Nat) (g : Graph) where
  v : Nat → V
  inj : ∀ ⦃i j⦄, i < n → j < n → v i = v j → i = j
  preserve : ∀ ⦃i j⦄, i < n → j < n → edge i j ∈ g → G.Adj (v i) (v j)

def Petersen := Nonempty (G.Model 10 P)
def Tietze := Nonempty (G.Model 12 T)
def Exceptional := G.Petersen ∨ G.Tietze

variable {G} {x y z u : V} {e d s : E} {n : Nat} {g : Graph} {i j : Nat}

theorem star_joins (a : G.Join x e y) (b : G.Join x d z) (c : G.Join x s u)
    (yz : y ≠ z) (yu : y ≠ u) (zu : z ≠ u) : G.Star x e d s := by
  have ed : e ≠ d := by rintro rfl; exact yz (b.unique a)
  have es : e ≠ s := by rintro rfl; exact yu (c.unique a)
  have ds : d ≠ s := by rintro rfl; exact zu (c.unique b)
  obtain ⟨l,t⟩ := G.star a.left b.left ed
  have hs := ((t.all _ c.left).resolve_left es.symm).resolve_left ds.symm
  exact hs.symm ▸ t

namespace Model
variable (U : G.Model n g)

theorem saturated (hi : i < n) (fi : fullAt n g i = true) :
    G.Live (U.v i) ∧ ¬G.Leaf (U.v i) ∧
      ∀ y, G.Adj (U.v i) y → ∃ j ∈ nbrs n g i, U.v j = y := by
  obtain ⟨a,b,c,ma,mb,mc,ab,ac,bc⟩ := three fi
  obtain ⟨ha,ea⟩ := neighbor.mp ma
  obtain ⟨hb,eb⟩ := neighbor.mp mb
  obtain ⟨hc,ec⟩ := neighbor.mp mc
  obtain ⟨e,ja⟩ := U.preserve hi ha ea
  obtain ⟨d,jb⟩ := U.preserve hi hb eb
  obtain ⟨s,jc⟩ := U.preserve hi hc ec
  have st := star_joins ja jb jc (fun h => ab (U.inj ha hb h))
    (fun h => ac (U.inj ha hc h)) (fun h => bc (U.inj hb hc h))
  refine ⟨⟨_,ja.left⟩,st.not_leaf,?_⟩
  rintro y ⟨t,hy⟩
  rcases st.all _ hy.left with rfl | rfl | rfl
  · exact ⟨_,ma,hy.unique ja⟩
  · exact ⟨_,mb,hy.unique jb⟩
  · exact ⟨_,mc,hy.unique jc⟩

theorem whole (fi : full n g = true) (pos : 0 < n) (conn : G.Connected) :
    ∀ x, G.Live x → ∃ i, i < n ∧ U.v i = x := by
  have sat := fun i hi => U.saturated (i := i) hi (List.all_eq_true.mp fi _ (List.mem_range.mpr hi))
  refine conn (fun x => ∃ i, i < n ∧ U.v i = x) ⟨_,(sat 0 pos).1,0,pos,rfl⟩ ?_
  rintro x y a ⟨i,hi,rfl⟩
  obtain ⟨j,hj,eq⟩ := (sat i hi).2.2 y a
  exact ⟨j,(neighbor.mp hj).1,eq⟩

include U in
theorem no_leaf (fi : full n g = true) (pos : 0 < n) (conn : G.Connected)
    (h : G.Live x) : ¬G.Leaf x := by
  obtain ⟨i,hi,rfl⟩ := U.whole fi pos conn x h
  exact (U.saturated hi (List.all_eq_true.mp fi _ (List.mem_range.mpr hi))).2.1

theorem reflect (fi : full n g = true) (hi : i < n) (hj : j < n)
    (h : G.Adj (U.v i) (U.v j)) : edge i j ∈ g := by
  obtain ⟨k,mk,eq⟩ := (U.saturated hi (List.all_eq_true.mp fi _ (List.mem_range.mpr hi))).2.2 _ h
  obtain ⟨hk,he⟩ := neighbor.mp mk
  rw [U.inj hk hj eq] at he
  exact he

end Model

theorem every_edge (G : Net V E) (e : E) : G.Interior G.Live e := fun _ i => ⟨_,i⟩

theorem no_leaves_site (no : ∀ x, G.Live x → ¬G.Leaf x) : G.Site G.Live := by
  refine ⟨?_,fun _ e _ _ _ _ h => False.elim (h (G.every_edge e)),?_⟩
  · intro x h
    refine ⟨no x h,?_⟩
    rintro ⟨y,⟨e,j⟩,leaf⟩
    exact no y ⟨_,j.right⟩ leaf
  · rintro x y z _ _ hz ⟨e,j⟩
    exact False.elim (hz ⟨e,j.right⟩)

def Model.chart (U : G.Model n g) (fi : full n g = true) (pos : 0 < n) (conn : G.Connected) :
    G.Chart G.Live n g where
  site := no_leaves_site (fun _ => U.no_leaf fi pos conn)
  v := U.v
  inj := U.inj
  inside := fun _ hi => (U.saturated hi (List.all_eq_true.mp fi _ (List.mem_range.mpr hi))).1
  cover := U.whole fi pos conn
  reflect := fun _ _ => U.reflect fi

theorem Exceptional.no_leaf (h : G.Exceptional) (conn : G.Connected)
    (live : G.Live x) : ¬ G.Leaf x := by
  rcases h with hp|ht
  · obtain ⟨U⟩ := hp
    exact U.no_leaf fullP (by decide) conn live
  · obtain ⟨U⟩ := ht
    exact U.no_leaf fullT (by decide) conn live

end Network.Net
