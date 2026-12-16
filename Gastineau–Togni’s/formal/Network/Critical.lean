import Network.ExpandLift

/-! Minimal counterexample to the version with prescribed leaf colors.
A strict cost improvement may violate prescriptions. Equality after
projection and lifting forces their preservation in the smaller graph. -/
namespace Network.Net
variable {V E : Type} (G : Net V E) (N : Catalog V) (M : Catalog E)

/-- Convert the given minimum coloring and keep all its leaf colors. -/
def Realized (f : Paint E) :=
  ∃ g, G.Packing g ∧ M.cost g ≤ M.cost f ∧ G.Pinned f g

def Reserved := ∀ f, G.Minimum M f → G.Realized M f

structure Critical (f : Paint E) : Prop where
  conn : G.Connected
  good : ¬G.Exceptional
  input : G.Minimum M f
  fail : ¬G.Realized M f
  small : ∀ H : Net V E, H.Connected → ¬H.Exceptional → H.order N < G.order N → H.Reserved M

variable {G N M} {f g : Paint E}

theorem Reserved.use (sol : G.Reserved M) (pf : G.Proper f) :
    ∃ h, G.Packing h ∧ M.cost h ≤ M.cost f ∧ (M.cost f ≤ M.cost h → G.Pinned f h) := by
  by_cases mf : G.Minimum M f
  · obtain ⟨h,p,le,keep⟩ := sol _ mf
    exact ⟨h,p,le,fun _ => keep⟩
  obtain ⟨u,mu⟩ := G.minimum M
  obtain ⟨h,p,le,_⟩ := sol _ mu
  refine ⟨h,p,Nat.le_trans le (mu.2 _ pf),?_⟩
  intro same
  have low := Nat.le_trans same le
  exact False.elim (mf ⟨pf,fun v pv => Nat.le_trans low (mu.2 _ pv)⟩)

theorem Reserved.solved (sol : G.Reserved M) : G.Solved M := by
  intro u pu
  obtain ⟨h,p,le,_⟩ := sol.use pu
  exact ⟨h,p,le⟩

theorem critical_of_failure (N : Catalog V) (conn : G.Connected) (ok : ¬G.Exceptional)
    (fail : ¬G.Reserved M) : ∃ H : Net V E, ∃ f, H.Critical N M f := by
  let Bad := fun H : Net V E => H.Connected ∧ ¬H.Exceptional ∧ ¬H.Reserved M
  obtain ⟨⟨H,h,k,m⟩,best⟩ := minimize (fun H : {L // Bad L} => H.val.order N)
    ⟨G,conn,ok,fail⟩
  have ex : ∃ f, H.Minimum M f ∧ ¬H.Realized M f := by
    exact Classical.byContradiction (fun no =>
      m (fun f mf => Classical.byContradiction (fun bad => no ⟨f,mf,bad⟩)))
  obtain ⟨f,mf,no⟩ := ex
  refine ⟨H,f,h,k,mf,no,?_⟩
  intro K cx good lt
  apply Classical.byContradiction
  exact fun bad => Nat.not_le_of_lt lt (best ⟨K,cx,good,bad⟩)

namespace Critical

theorem transfer (B : G.Critical N M f) (mg : G.Minimum M g) (keep : G.Pinned f g) :
    G.Critical N M g := by
  refine ⟨B.conn,B.good,mg,?_,B.small⟩
  rintro ⟨u,p,le,k⟩
  exact B.fail ⟨u,p,Nat.le_trans le (mg.2 _ B.input.1),keep.trans k⟩

theorem long {C : Type} {S : G.State C} (B : G.Critical N M S.f) (A : Family S)
    (bound : ∀ U : G.State C, M.cost U.f ≤ M.cost S.f) : A.Long := by
  refine (A.long_or_triangle M bound).resolve_right ?_
  rintro ⟨D,u,pu,le,keep⟩
  have conn := D.fan.connected B.conn
  by_cases ex : D.reduced.Exceptional
  · rcases ex with hp|ht
    · exact B.good (.inr (D.expandsP B.conn hp))
    · obtain ⟨v,pv,cv⟩ := D.expandsT B.conn ht M S.f S.proper
      refine B.fail ⟨v,pv,cv,?_⟩
      intro x e i leaf
      have no : D.reduced.Exceptional := .inr ht
      have out := D.leaf_out leaf
      exact False.elim (no.no_leaf conn ⟨e,(D.fan.outside out).mpr i⟩ (D.fan.leaf out leaf))
  have smaller := B.small D.reduced conn ex (D.smaller N)
  obtain ⟨g,pg,cost,pin⟩ := smaller.use pu
  obtain ⟨v,pv,cv,eq⟩ := D.lift M pg
  have lower := B.input.2 v pv.1
  have k := pin (by omega)
  refine B.fail ⟨v,pv,by omega,keep.trans (Pinned.trans ?_ eq)⟩
  intro x e i leaf
  have out := D.leaf_out leaf
  exact k ((D.fan.outside out).mpr i) (D.fan.leaf out leaf)

#print axioms long
end Critical
end Network.Net
