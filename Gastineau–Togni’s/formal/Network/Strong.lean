import Network.Targeted
import Network.Cut

/-! After a set of edges is split, select at most one marked vertex per
component. The original distances between blank edges survive putting
the edges back with exactly the prescribed ordinary colors. -/
namespace Network.Net
variable {V E : Type} {G : Net V E} {S : E → Prop} {U P : V → Prop}
  {M : Catalog E} {f : Paint E} {x y : V} {e : E}

def PartOff (G : Net V E) (S : E → Prop) (P : V → Prop) :=
  ∀ ⦃x y d⦄, G.I x d → G.I y d → ¬S d → P x → P y

def Designated (G : Net V E) (S : E → Prop) (U : V → Prop) :=
  ∀ x, U x → (G.Marked x ∨ ∃ e, G.I x e ∧ S e) ∧
    ∀ y, U y → x ≠ y → ∃ P : V → Prop, G.PartOff S P ∧ P x ∧ ¬P y

namespace Split

def targets (U : V → Prop) : Vertex V E → Prop := Sum.elim U (fun _ => False)
def side (P : V → Prop) : Vertex V E → Prop := Sum.elim P (fun t => P t.1)

theorem part (p : G.PartOff S P) : (net G S).Part (side P) := by
  rintro u v ⟨e,j⟩
  cases e with
  | inl d =>
    obtain ⟨a,rfl,ia,na⟩ := old j.left
    obtain ⟨b,rfl,ib,_⟩ := old j.right
    exact p ia ib na
  | inr t =>
    rcases (fresh j.left).2.2 with rfl|rfl <;>
      rcases (fresh j.right).2.2 with rfl|rfl <;> exact id

theorem separated (sel : G.Designated S U) : (net G S).Separated (targets U) := by
  intro u _ a
  cases u with
  | inr t => exact False.elim a
  | inl x =>
    obtain ⟨mark,apart⟩ := sel _ a
    constructor
    · have tip : ∀ e, G.I x e → S e → (net G S).Marked (.inl x) :=
        fun _ i h => ⟨_,⟨_,cut i h⟩,tip_leaf _ _ _⟩
      rcases mark with ⟨y,⟨d,j⟩,leaf⟩|⟨e,i,s⟩
      · by_cases s : S d
        · exact tip d j.left s
        exact ⟨_,⟨_,keep j s⟩,old_leaf S leaf⟩
      exact tip e i s
    intro v _ b ne
    cases v with
    | inr t => exact False.elim b
    | inl y =>
      obtain ⟨P,p,h,k⟩ := apart y b (fun eq => ne (congrArg Sum.inl eq))
      exact ⟨_,part p,h,k⟩

theorem strong (test : CheckedTable) (N : Catalog V) (sel : G.Designated S U)
    (conn : G.Connected) (openEdge : ∃ x e, G.I x e ∧ S e)
    (p : G.Proper f) (opt : G.OffOptimal S M f) :
    ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f ∧ (∀ e, S e → g e = f e) ∧
      (∀ ⦃x d e⦄, G.I x d → G.I x e → S d → g e ≠ none) ∧ ∀ x, U x → G.Avoid x g := by
  have ord := opt.ordinary p
  obtain ⟨mf,same⟩ := minimum N p opt
  obtain ⟨g,pg,le,pin,av⟩ := Rooted.targeted test (N.sum (N.product M)) (M.sum (N.product M))
    (rooted conn openEdge) (separated sel) _ mf.1
  have kept := pin (mf.2 _ pg.1)
  rw [same] at le
  refine ⟨_,restored ord pg kept,Nat.le_trans (cost ord N M g) le,fun _ h => saved h,
    fun _ _ _ j i h b => on_border ord pg b i _ j h,?_⟩
  intro x ux e b y i
  obtain ⟨n,a⟩ := blank ord b
  have z := av (.inl x) ux (d := .inl e) a (.inl y) ⟨i,n⟩
  exact ⟨fun eq => z.1 (congrArg Sum.inl eq),
    fun ⟨_,j⟩ => z.2 ⟨_,keep j (on_border ord pg b i _ j.left)⟩⟩

#print axioms strong
end Split
end Network.Net
