import Network.Catalogs
import Packing.Certificates

/-!
The public graph model. All labels are real. The list at a vertex is
the list of incident edges in any order. Every edge has exactly two
distinct endpoints, the graph is simple and all degrees are at most
three. Vertex and edge catalogs in the theorems supply finiteness.
-/
namespace Network
open Packing.Local

structure Subcubic (V E : Type) where
  row : V → List E
  distinct : ∀ x, (row x).Nodup
  degree : ∀ x, (row x).length ≤ 3
  ends : ∀ e, ∃ x y, x ≠ y ∧ e ∈ row x ∧ e ∈ row y ∧
    ∀ z, e ∈ row z → z = x ∨ z = y
  simple : ∀ ⦃x y e d⦄, x ≠ y → e ∈ row x → e ∈ row y → d ∈ row x → d ∈ row y → e = d

namespace Subcubic
variable {V E : Type} (G : Subcubic V E)

def Cubic := ∀ x, (G.row x).length = 3
def Adj (x y : V) := ∃ e, e ∈ G.row x ∧ e ∈ G.row y ∧ x ≠ y
def Close (x y : V) := x = y ∨ G.Adj x y ∨ ∃ z, G.Adj x z ∧ G.Adj z y
def Connected := ∀ P : V → Prop, (∃ x, P x) →
  (∀ ⦃x y⦄, G.Adj x y → P x → P y) → ∀ x, P x

def Isomorphic (n : Nat) (g : Graph) := ∃ v : Nat → V,
  (∀ ⦃i j⦄, i < n → j < n → v i = v j → i = j) ∧
  (∀ x, ∃ i, i < n ∧ v i = x) ∧
  (∀ ⦃i j⦄, i < n → j < n → (G.Adj (v i) (v j) ↔ edge i j ∈ g))

def Petersen := G.Isomorphic 10 P
def Tietze := G.Isomorphic 12 T
def Exceptional := G.Petersen ∨ G.Tietze

/-- Equal ordinary colors cannot meet. -/
def Proper (f : Paint E) :=
  ∀ ⦃x e d a⦄, e ∈ G.row x → d ∈ G.row x → f e = some a → f d = some a → e = d

/-- Special edges have all endpoints at pairwise distance at least
three across distinct edges, in the original graph. -/
def Packing (f : Paint E) := G.Proper f ∧
  ∀ ⦃e d⦄, f e = none → f d = none → e ≠ d →
    ∀ ⦃x y⦄, e ∈ G.row x → d ∈ G.row y → ¬G.Close x y

def FullEnds (f : Paint E) := ∀ ⦃e x⦄, f e = none → e ∈ G.row x → (G.row x).length = 3

def Optimal (M : Catalog E) (f : Paint E) := ∀ g, G.Proper g → M.cost f ≤ M.cost g

abbrev Tip (V : Type) := V × Fin 3
abbrev Vert (V : Type) := V ⊕ Tip V
abbrev Label (V E : Type) := E ⊕ Tip V
def tips (N : Catalog V) := N.product (Catalog.fin 3)

def spare (x : V) := (Catalog.fin 3).all.take (3-(G.row x).length)

def padded (x : V) : List (Label V E) :=
  (G.row x).map Sum.inl ++ (G.spare x).map fun i => Sum.inr (x,i)

def inc : Vert V → Label V E → Prop
  | .inl x, e => e ∈ G.padded x
  | .inr t, e => e = .inr t ∧ t.2 ∈ G.spare t.1

variable {G} {x y z : V} {e d : E} {s t : Tip V} {u v : Vert V} {a b : Label V E}

@[simp] theorem original : G.inc (.inl x) (.inl e) ↔ e ∈ G.row x := by simp [inc,padded]
@[simp] theorem port : G.inc (.inl x) (.inr t) ↔ x = t.1 ∧ t.2 ∈ G.spare x := by
  obtain ⟨z,i⟩ := t
  simp [inc,padded]
  exact and_comm

theorem spare_len (G : Subcubic V E) (x : V) :
    (G.spare x).length = 3-(G.row x).length := by
  have bound : 3-(G.row x).length ≤ 3 := by omega
  simp [spare,Catalog.fin,Nat.min_eq_left bound]

theorem padded_len (G : Subcubic V E) (x : V) : (G.padded x).length = 3 := by
  simp [padded,spare_len,Nat.add_sub_of_le (G.degree x)]

theorem padded_distinct (G : Subcubic V E) (x : V) : (G.padded x).Nodup := by
  have sd : (G.spare x).Nodup := (Catalog.fin 3).nodup.sublist (List.take_sublist _ _)
  refine List.nodup_append.mpr ⟨Lists.map_inj (fun _ _ => Sum.inl.inj) (G.distinct x),
    Lists.map_inj (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2) sd,?_⟩
  intro u hu v hv
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
  intro h
  contradiction

theorem on_old (h : G.inc u (.inl e)) : ∃ x, u = .inl x ∧ e ∈ G.row x := by
  cases u with
  | inl x => exact ⟨_,rfl,original.mp h⟩
  | inr t => exact False.elim (by have k := h.1; contradiction)

theorem on_new (h : G.inc u (.inr t)) :
    t.2 ∈ G.spare t.1 ∧ (u = .inl t.1 ∨ u = .inr t) := by
  cases u with
  | inl x =>
    obtain ⟨eq,k⟩ := port.mp h
    exact ⟨eq ▸ k,.inl (congrArg Sum.inl eq)⟩
  | inr s =>
    have st := Sum.inr.inj h.1
    subst s
    exact ⟨h.2,.inr rfl⟩

theorem new_leaf (h : G.inc (.inr t) a) (k : G.inc (.inr t) b) : a = b :=
  h.1.trans k.1.symm

theorem both_old (ne : u ≠ v) (h : G.inc u a) (k : G.inc v a)
    (i : G.inc u b) (j : G.inc v b) : a = b := by
  cases u with
  | inr _ => exact new_leaf h i
  | inl x =>
    cases v with
    | inr _ => exact new_leaf k j
    | inl y =>
      have xy : x ≠ y := fun eq => ne (congrArg Sum.inl eq)
      cases a with
      | inr t => exact False.elim (xy ((port.mp h).1.trans (port.mp k).1.symm))
      | inl e =>
        cases b with
        | inr t => exact False.elim (xy ((port.mp i).1.trans (port.mp j).1.symm))
        | inl d =>
          exact congrArg Sum.inl (G.simple xy (original.mp h) (original.mp k)
            (original.mp i) (original.mp j))

theorem ends_inc (h : G.inc u a) :
    ∃ v, u ≠ v ∧ G.inc v a ∧ ∀ w, G.inc w a → w = u ∨ w = v := by
  cases a with
  | inl e =>
    obtain ⟨x,y,ne,ix,iy,all⟩ := G.ends e
    have total : ∀ w, G.inc w (.inl e) → w = .inl x ∨ w = .inl y := by
      intro w i
      obtain ⟨z,rfl,m⟩ := on_old i
      exact (all _ m).imp (congrArg Sum.inl) (congrArg Sum.inl)
    rcases total _ h with rfl|rfl
    · exact ⟨_,fun k => ne (Sum.inl.inj k),original.mpr iy,total⟩
    · exact ⟨_,fun k => ne (Sum.inl.inj k.symm),original.mpr ix,fun _ i => (total _ i).symm⟩
  | inr t =>
    obtain ⟨m,rfl|rfl⟩ := on_new h
    · exact ⟨.inr t,by simp,⟨rfl,m⟩,fun _ i => (on_new i).2⟩
    · exact ⟨.inl t.1,by simp,port.mpr ⟨rfl,m⟩,fun _ i => (on_new i).2.symm⟩

theorem cubic_inc (i : G.inc u a) (j : G.inc u b) (ne : a ≠ b) :
    ∃ c, G.inc u c ∧ a ≠ c ∧ b ≠ c ∧ ∀ t, G.inc u t → t = a ∨ t = b ∨ t = c := by
  cases u with
  | inr t => exact False.elim (ne (new_leaf i j))
  | inl x =>
    have len := G.padded_len x
    have nd := G.padded_distinct x
    simp only [inc] at i j ⊢
    generalize G.padded x = row at len nd i j ⊢
    match row with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
    | [d,e,f] =>
      simp at nd i j ⊢
      grind

def pad (G : Subcubic V E) : Net (Vert V) (Label V E) where
  I := G.inc
  ends := ends_inc
  simple := both_old
  cubic := cubic_inc

end Subcubic
end Network
