import Network.RootCritical
import Network.Induction

/-! The second induction. Neither kind of contraction can remove the
pendant edge. A two-port contraction is only used away from its root. -/
namespace Network.Net
open Packing.Local
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {R : V → Prop} {M : Catalog E} {N : Catalog V} {x : V} {e : E}
  {f : Paint E} {n : Nat} {g : Graph}

namespace RootCritical

theorem no_cut (B : G.RootCritical N M x e f) (D : G.Chart R n g) (paid : G.Paid M R f)
    (away : ∀ y, R y → G.Away x y) : D.Irreducible := by
  intro i j a d c gates size ok one bd buf
  obtain ⟨mf,same,l,m,ne,il,im,hl,hm,has⟩ := paid.funds
  obtain ⟨u,v,ou,ov,F⟩ := gates.tripod il has
  obtain ⟨k,hk,ki,kj⟩ : ∃ k, k < n ∧ k ≠ i ∧ k ≠ j := by
    by_cases h : 0 = i ∨ 0 = j
    · by_cases w : 1 = i ∨ 1 = j
      · exact ⟨2,by omega,by omega,by omega⟩
      · exact ⟨1,by omega,by omega,by omega⟩
    · exact ⟨0,by omega,by omega,by omega⟩
  have small := F.smaller N (D.inside hk) (fun h => ki (D.inj hk gates.left h))
    (fun h => ou (h ▸ D.inside hk)) (fun h => ov (h ▸ D.inside hk))
    (fun h => kj (D.inj hk gates.right h))
  obtain ⟨w,pw,cw,keep⟩ := gates.push F M mf.1 same ne il im hl hm
  obtain ⟨z,pz,cz,az,pin⟩ := (B.smaller F.fan small).use pw
  obtain ⟨t,pt,ct,eq,patch⟩ := gates.pull_details F M pz ok one bd buf
  have lower := mf.2 t pt.1
  have k := pin (by omega)
  refine B.fail ⟨t,pt,mf.same_cost pt.1 (by omega),keep.trans (Pinned.trans ?_ eq),?_⟩
  · intro y a ia leaf
    have out : ¬R y := fun r => (D.site.good r).1 leaf
    exact k ((F.fan.outside out).mpr ia) (F.fan.leaf out leaf)
  apply F.fan.lift_avoid az
  · exact fun _ _ r _ ix => away _ (r _ ix)
  exact fun _ h off => (patch.agree off).symm.trans h

theorem ordered (B : G.RootCritical N M x e S.f) (book : CheckedTable) (K : Family.Duo L) (mf : G.Minimum M S.f)
    (away : ∀ y, K.area y → G.Away x y) (order : K.n ≤ K.m) : G.Patchable K.area := by
  by_cases op : K.Free
  · exact K.patchable op
  obtain ⟨F,anchor⟩ := K.numbered
  obtain ⟨ch,matching,D,ex⟩ := F.chart
  have size : (F.word.length,K.m) ∈ Packing.Dense.sizes := by
    rw [F.length]
    exact K.size op order
  exact Chart.read_word book B.good (B.no_cut D (K.paid M mf) away) ex size
    (F.accepted anchor op) matching

theorem repair (B : G.RootCritical N M x e S.f) (book : CheckedTable) (mf : G.Minimum M S.f)
    (K : Family.Duo L) (away : ∀ y, K.area y → G.Away x y) : G.Patchable K.area := by
  rcases Nat.le_total K.n K.m with h|h
  · exact B.ordered book K mf away h
  rw [←K.swap_area] at away ⊢
  exact B.ordered book K.swap mf away h

theorem impossible (B : G.RootCritical N M x e f) (book : CheckedTable) : False := by
  obtain ⟨u,D,col⟩ := B.normalize
  have mf := D.input
  let Index := Fin (M.cost u)
  let H := Catalog.fin (M.cost u)
  have opt : ∀ T : G.State Index, G.Minimum M T.f :=
    fun T => mf.same_cost T.proper (T.cost_le M)
  obtain ⟨T,A,hi,pin,settled⟩ := Family.settle H D.root mf.state col
  have crit := D.transfer (opt T) pin
  have bound : ∀ U : G.State Index, M.cost U.f ≤ M.cost T.f := fun U => (opt U).2 _ T.proper
  apply crit.fail
  exact (crit.long A bound).finish_root H hi (opt T) crit.root
    (crit.big A bound) settled (crit.repair book (opt T))

end RootCritical

theorem root_prescribed (book : CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (root : G.Pendant x e) : G.RootReserved M x := by
  intro f mf
  apply Classical.byContradiction
  intro bad
  let Bad := fun K : Net V E => ∃ y u, K.Connected ∧ K.Pendant y e ∧
    K.Minimum M u ∧ ¬K.RootSolution M y u
  obtain ⟨⟨H,y,u,con,pe,mu,fail⟩,best⟩ := minimize (fun K : {J // Bad J} => K.val.order N)
    ⟨G,x,f,conn,root,mf,bad⟩
  have crit : H.RootCritical N M y e u := by
    refine ⟨con,pe,mu,fail,?_⟩
    intro K z q p lt g mg
    exact Classical.byContradiction (fun no =>
      Nat.not_le_of_lt lt (best ⟨K,z,g,q,p,mg,no⟩))
  exact crit.impossible book

theorem root_by_table (book : CheckedTable) (N : Catalog V) (M : Catalog E)
    (conn : G.Connected) (root : G.Pendant x e) :
    ∃ g, G.Packing g ∧ G.Minimum M g ∧ G.Avoid x g := by
  obtain ⟨f,mf⟩ := G.minimum M
  obtain ⟨g,p,m,_,a⟩ := root_prescribed book N M conn root f mf
  exact ⟨g,p,m,a⟩

#print axioms root_prescribed
#print axioms root_by_table
end Network.Net
