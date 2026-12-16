import Network.Strong
import Network.Rooted
import Network.Bridges

/-! Cut any nonempty edge set whose deletion preserves resistance. In each resulting component
one may name a deficient vertex. All named vertices get the extra step
in a single optimum packing with the cut colors fixed. -/
namespace Network.Subcubic
variable {V E : Type} {G : Subcubic V E} {S : E → Prop} {U P : V → Prop}
  {M : Catalog E} {f : Paint E}

def PartOff (G : Subcubic V E) (S : E → Prop) (P : V → Prop) :=
  ∀ ⦃x y d⦄, d ∈ G.row x → d ∈ G.row y → ¬S d → P x → P y

def Assigned (G : Subcubic V E) (S : E → Prop) (U : V → Prop) :=
  ∀ x, U x → ((G.row x).length ≤ 2 ∨ ∃ e, e ∈ G.row x ∧ S e) ∧
    ∀ y, U y → x ≠ y → ∃ P : V → Prop, G.PartOff S P ∧ P x ∧ ¬P y

def liftTargets (U : V → Prop) : Vert V → Prop := Sum.elim U (fun _ => False)

theorem PartOff.pad (a : G.PartOff S P) :
    G.pad.PartOff (splitSet S) (fun x => P (unpad x)) := by
  intro x y d i j off
  cases d with
  | inl e =>
    obtain ⟨u,rfl,h⟩ := on_old i
    obtain ⟨v,rfl,k⟩ := on_old j
    exact a h k off
  | inr t =>
    rcases (on_new i).2 with rfl|rfl <;> rcases (on_new j).2 with rfl|rfl <;> exact id

theorem Assigned.pad (a : G.Assigned S U) :
    G.pad.Designated (splitSet S) (liftTargets U) := by
  intro v uv
  cases v with
  | inr t => exact False.elim uv
  | inl x =>
    obtain ⟨atx,apart⟩ := a x uv
    constructor
    · rcases atx with h|⟨e,i,s⟩
      · left
        exact Classical.byContradiction fun no => by have := full no; omega
      exact .inr ⟨.inl e,original.mpr i,s⟩
    intro w uw ne
    cases w with
    | inr t => exact False.elim uw
    | inl y =>
      obtain ⟨P,p,px,py⟩ := apart _ uw (fun eq => ne (congrArg Sum.inl eq))
      exact ⟨_,p.pad,px,py⟩

theorem minimum (G : Subcubic V E) (M : Catalog E) : ∃ f, G.Proper f ∧ G.Optimal M f := by
  have empty : G.Proper (fun _ => none) := by
    intro x e d a _ _ h; contradiction
  obtain ⟨⟨f,p⟩,m⟩ := minimize (fun g : {h // G.Proper h} => M.cost g.val) ⟨_,empty⟩
  exact ⟨f,p,fun g pg => m ⟨g,pg⟩⟩

theorem fixed_with_roots_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (any : ∃ d, S d) (sel : G.Assigned S U)
    (p : G.Proper f) (opt : G.OffOptimal S M f) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧
      (∀ e, S e → g e = f e) ∧ G.Protected S g ∧ ∀ x, U x → G.Avoid x g := by
  obtain ⟨e,se⟩ := any
  obtain ⟨x,_,_,ix,_⟩ := G.ends e
  have active : ∃ y d, G.pad.I y d ∧ splitSet S d :=
    ⟨.inl x,.inl e,original.mpr ix,se⟩
  obtain ⟨u,⟨pu,h⟩,_,cu⟩ := extend p N M
  obtain ⟨v,pv,cv,agrees,clear,avoid⟩ :=
    Net.Split.strong test (N.sum (tips N)) sel.pad (connected conn) active pu (opt.pad N cu)
  refine ⟨trim v,line_iff.mpr (trim_dist pv.distant),trim_ends pv,?_,?_,?_,?_⟩
  · intro g pg
    rw [cu] at cv
    exact Nat.le_trans (trim_cost v M N) (Nat.le_trans cv (opt.optimal g pg))
  · intro d sd
    exact (agrees (.inl d) sd).trans (congrFun h d)
  · intro y d s i j sd
    exact @clear (.inl y) (.inl d) (.inl s) (original.mpr i) (original.mpr j) sd
  intro y uy d z hd j
  have t := avoid (.inl y) uy (d := .inl d) hd (.inl z) (original.mpr j)
  exact ⟨fun eq => t.1 (congrArg Sum.inl eq),fun adj => t.2 (old_adj.mpr adj)⟩

theorem assigned_from_table (test : Net.CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (cut : ∀ d, S d → G.Bridge d) (any : ∃ d, S d)
    (sel : G.Assigned S U) :
    ∃ g, G.LinePacking g ∧ G.FullEnds g ∧ G.Optimal M g ∧ G.Protected S g ∧
      ∀ x, U x → G.Avoid x g := by
  obtain ⟨f,pf,opt⟩ := G.minimum M
  obtain ⟨g,p,m,o,_,q,s⟩ := fixed_with_roots_from_table test N M conn any sel pf
    (Bridge.optimal cut opt)
  exact ⟨g,p,m,o,q,s⟩

#print axioms fixed_with_roots_from_table
#print axioms assigned_from_table
end Network.Subcubic
