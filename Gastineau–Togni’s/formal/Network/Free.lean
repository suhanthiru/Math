import Network.Duo
import Network.TwoPort

/-! If two arcs are compatible, rotations give a patch. The two
original defects also pay for a local change in the other cases. -/
namespace Network.Net.Family.Duo
variable {V E C : Type} {G : Net V E} {S T : G.State C} {A : Family S}
    {L : A.Long} (K : Duo L) {e : E} {k : C}

def Free := ∃ p q : A.Slot, p.1 = K.a ∧ q.1 = K.b ∧ ¬L.layout.Conflict p q

theorem reversed (h : K.swap.Free) : K.Free := by
  obtain ⟨p,q,hp,hq,ok⟩ := h
  exact ⟨q,p,hq,hp,fun c => ok (L.layout.conflict_sym (L.rules K.high) c)⟩

theorem paid (M : Catalog E) (mf : G.Minimum M S.f) : G.Paid M K.area S.f := by
  obtain ⟨x,_,j⟩ := S.ends (S.uncolored K.a)
  exact ⟨⟨mf,K.common A.initial,S.hole K.a,S.hole K.b,fun eq => K.ne (S.injective eq),
    K.interior K.first (A.runs _).has,K.interior K.second (A.runs _).has,
    S.uncolored _,S.uncolored _,x,j.left⟩⟩

theorem only (pt : A.Prepared T) (h : G.Interior K.area (T.hole k)) : K.ofIndex k := by
  obtain ⟨i,eq⟩ := (pt.runs k).has
  rw [←eq] at h
  exact K.index (p := ⟨k,i⟩) (h _ ((A.ring k).join i).left)

theorem free_solution (op : K.Free) :
    ∃ T : G.State C, A.Prepared T ∧ G.Far (T.hole K.a) (T.hole K.b) := by
  obtain ⟨⟨u,i⟩,⟨v,j⟩,x,y,ok⟩ := op
  change u = K.a at x
  change v = K.b at y
  subst u v
  obtain ⟨U,pu,ha,_⟩ := A.initial.rotate K.a i
  obtain ⟨T,pt,hb,rest,_⟩ := pu.rotate K.b j
  refine ⟨T,pt,?_⟩
  rw [rest _ K.ne,ha,hb]
  exact L.far (s := ⟨K.a,i⟩) (t := ⟨K.b,j⟩) K.ne ok

theorem patchable (op : K.Free) : G.Patchable K.area := by
  classical
  obtain ⟨T,pt,far⟩ := K.free_solution op
  intro f common
  let h := fun e => if G.Interior K.area e then T.f e else f e
  have same : ∀ ⦃x e⦄, K.area x → G.I x e → h e = T.f e := by
    intro x e hx i
    unfold h
    split
    · rfl
    next no => exact (common hx i no).trans (K.common pt hx i no).symm
  have blank : ∀ ⦃e⦄, G.Interior K.area e → h e = none → e = T.hole K.a ∨ e = T.hole K.b := by
    intro e t he
    have m : T.f e = none := by simpa [h,t] using he
    obtain ⟨k,rfl⟩ := T.covers e m
    exact (K.only pt t).imp (congrArg T.hole) (congrArg T.hole)
  refine ⟨h,fun _ no => if_neg no,?_,⟨[T.hole K.a,T.hole K.b],Nat.le_refl _,?_⟩,
    fun _ t _ _ i => K.site.good (t _ i),?_⟩
  · intro x hx e d a i j he hd
    rw [same hx i] at he
    rw [same hx j] at hd
    exact T.proper i j he hd
  · intro e t he
    simpa using blank t he
  · intro e d te he td hd ne
    rcases blank te he with rfl|rfl <;> rcases blank td hd with rfl|rfl
    · contradiction
    · exact far
    · exact far.rev
    · contradiction

end Network.Net.Family.Duo
