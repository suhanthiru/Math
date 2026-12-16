import Network.GapPath
import Network.TwoPort

/-! Combine the two disjoint interchanges and the checked response. -/
namespace Network.Net.Chart
open Hue Packing.Local Packing.Gaps
variable {V E : Type} {G : Net V E} {R : V → Prop} {n : Nat} {g : Graph}
  {D : G.Chart R n g} {u f v : Paint E} {b a : Hue} {x : V} {e d : E}
  {s t i : Nat} {ports c : List Nat} {flip : Bool} {P : Palette}

def Arranged (D : G.Chart R n g) (v : Paint E) (P : Palette)
    (ports : List Nat) (s t : Nat) (flip : Bool) :=
  ∀ ⦃i d⦄, i < n → G.I (D.v i) d → ¬G.Interior R d →
    i ∈ ports ∧ v d = P.use (atPort s t flip i)

theorem Outside.arrange (q : D.Outside u b) (ex : D.ExactEdges) (ans : Answers n g ports) :
    ∃ (v : Paint E) (P : Palette), ∃ s t flip c, G.Proper v ∧
      (∀ e, v e = none → u e = none) ∧ D.Arranged v P ports s t flip ∧
      packing g c = true ∧ c.count 3 ≤ 1 ∧ fresh g ports s t flip c = true := by
  have ls := D.lists ex ans.1
  have plan : ∃ (Q : V → Prop), ∃ s t, G.Closed u X b Q ∧ Ready g ports s t ∧
      ∀ i ∈ ports, i < n → (Q (D.v i) ↔ i ≠ 0 ∧ (i = s ∨ i = t)) := by
    rcases ans.2 with h | ⟨s,ns,hs,m,all⟩
    · exact ⟨fun _ => False,0,0,fun _ _ a _ => a,h,by simp⟩
    obtain ⟨t,mt,nt,eq⟩ := q.partner ls hs ns m
    refine ⟨_,s,t,reach_closed _ _ _ _ (D.v s),all _ mt nt,?_⟩
    intro i mi hi
    rw [eq _ mi hi]
    grind
  obtain ⟨Q,s,t,cl,⟨flip,c,pack,one,valid⟩,reach⟩ := plan
  let W := fun y => Q y ∨ flip = true ∧ G.Reach u X b (D.v 0) y
  have cw : G.Closed u X b W := by
    rintro y z (q'|⟨f,k⟩) next
    · exact .inl (cl q' next)
    exact .inr ⟨f,k.more next⟩
  let P : Palette := ⟨X,b,third X b,complete q.ne⟩
  refine ⟨G.interchange u X b W,P,s,t,flip,c,interchange_proper cw q.proper,
    fun _ => interchange_hole.mp,?_,pack,one,valid⟩
  intro i e hi ix oe
  have mi := ls hi ix oe
  have zero : G.Reach u X b (D.v 0) (D.v i) ↔ i = 0 :=
    ⟨q.initial hi,fun eq => eq ▸ Reach.self _ _ _ _ _⟩
  have orig := q.same (D.inside hi) ix oe
  have yes : W (D.v i) ↔ (i ≠ 0 ∧ (i = s ∨ i = t)) ∨ flip = true ∧ i = 0 := by
    unfold W
    rw [zero,reach _ mi hi]
  refine ⟨mi,?_⟩
  by_cases a : W (D.v i)
  · rw [interchange_in ix a,orig]
    have h : atPort s t flip i = 1 := by
      unfold atPort
      rw [yes] at a
      split <;> split <;> grind
    rw [h]
    simp [Palette.use,P]
  rw [interchange_out cw ix a,orig]
  have h : atPort s t flip i = 0 := by
    unfold atPort
    rw [yes] at a
    split <;> split <;> grind
  rw [h]
  rfl

theorem Painted.no_collision (p : D.Painted v f c P) (fit : D.Arranged v P ports s t flip)
    (valid : fresh g ports s t flip c = true) (rx : R x) (ie : G.I x e) (id : G.I x d)
    (inside : G.Interior R e) (out : ¬G.Interior R d)
    (fe : f e = some a) (fd : f d = some a) : False := by
  obtain ⟨i,hi,rfl⟩ := D.cover rx
  obtain ⟨mi,ext⟩ := fit hi id out
  obtain ⟨r,row,col⟩ := p.2 inside (.inl ⟨_,ie⟩)
  rw [col] at fe
  rw [p.1 out,ext] at fd
  have same := Palette.inj fe fd
  have test := List.all_eq_true.mp (List.all_eq_true.mp valid _ mi) _ row.mem
  simp [row.touches_at hi ie,same] at test

theorem Painted.arranged_proper (p : D.Painted v f c P) (ok : packing g c = true)
    (fit : D.Arranged v P ports s t flip) (valid : fresh g ports s t flip c = true)
    (pv : G.Proper v) : G.Proper f := by
  intro x e d a ie id fe fd
  by_cases te : G.Interior R e
  · by_cases td : G.Interior R d
    · obtain ⟨m,em,cm⟩ := p.2 te (.inl ⟨_,ie⟩)
      obtain ⟨l,dl,cl⟩ := p.2 td (.inl ⟨_,id⟩)
      rw [cm] at fe
      rw [cl] at fd
      exact em.unique dl (Palette.inj fe fd) (Palette.ordinary fe) ok ie id
    exact False.elim (p.no_collision fit valid (te _ ie) ie id te td fe fd)
  by_cases td : G.Interior R d
  · exact False.elim (p.no_collision fit valid (td _ id) id ie td te fd fe)
  rw [p.1 te] at fe
  rw [p.1 td] at fd
  exact pv ie id fe fd

theorem improve {M : Catalog E} (paid : G.Paid M R f) (ex : D.ExactEdges)
    (ans : Answers n g ports) (hn : 0 < n) (a : G.Adj (D.v 0) x)
    (out : ¬R x) (h : G.Pendant x e) (he : f e = some b) : False := by
  obtain ⟨pf,cf,l,m,lm,il,im,fl,fm,_⟩ := paid.funds
  obtain ⟨u,q,keep⟩ := erase hn pf.1 cf a out h he
  obtain ⟨v,P,s,t,flip,c,pv,same,fit,ok,one,valid⟩ := q.arrange ex ans
  obtain ⟨w,p⟩ := D.paint v P ok
  have opt := pf.2 w (p.arranged_proper ok fit valid pv)
  obtain ⟨added,count,sub⟩ := p.cost ok
  have bound : M.cost w + 2 ≤ M.cost f + added.length := by
    apply M.budget [l,m] added (by simp [lm]) (by simp [fl,fm])
    intro d hd
    by_cases it : G.Interior R d
    · exact .inl (sub it hd)
    rw [p.1 it] at hd
    have blank := same _ hd
    rw [keep d it] at blank
    refine .inr ⟨blank,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl) <;> contradiction
  omega

#print axioms improve
end Network.Net.Chart
