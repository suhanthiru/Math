import Network.Word
import Network.Limit
import Packing.Mask

/-! Every pair without compatible arcs yields an accepted word.
The bit tests represent the two directions of link interference. -/
namespace Network.Net.Family.Panel.Numbering
open Packing.Dense
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  {K : Panel L} (F : K.Numbering) {i j : Nat} {p : A.Slot}

theorem hit (hj : j < K.m) (h : L.layout.Hit (F.J.slot j) p) :
    ∃ t, t < K.m ∧ p = F.J.slot t ∧ (t = j ∨ t = (j+1)%K.m) := by
  rcases h with rfl|rfl
  · exact ⟨j,hj,rfl,.inl rfl⟩
  · exact ⟨_,Nat.mod_lt _ K.mpos,(F.J.reduce (j+1)).symm,.inr rfl⟩

theorem near (hj : j < K.m) (h : L.layout.Near (F.J.slot j) p) :
    ∃ t, t < K.m ∧ p = F.J.slot t ∧
      ((t = j ∨ t = (j+1)%K.m) ∨ t = (j+K.m-1)%K.m ∨ t = (j+2)%K.m) := by
  rcases h with h|h|h
  · obtain ⟨t,ht,eq,r⟩ := F.hit hj h
    exact ⟨_,ht,eq,.inl r⟩
  · refine ⟨_,Nat.mod_lt _ K.mpos,?_,.inr (.inl rfl)⟩
    rw [F.J.reduce,h]
    apply L.layout.next_inj
    rw [L.layout.np]
    change F.J.slot j = F.J.slot (j+K.m-1+1)
    rw [show j+K.m-1+1=K.m+j by omega,F.J.period]
  · refine ⟨_,Nat.mod_lt _ K.mpos,?_,.inr (.inr rfl)⟩
    rw [F.J.reduce,h]
    rfl

theorem hit_inc (hj : j < K.m) (h : L.layout.Hit (F.J.slot j) p)
    (a : L.layout.link (F.I.slot i) p) :
    (incident K.m (F.code i)).testBit j = true := by
  obtain ⟨t,ht,rfl,v⟩ := F.hit hj h
  rw [F.write ht a]
  exact hit_bit K.m5 hj v

theorem near_inc (hj : j < K.m) (h : L.layout.Near (F.J.slot j) p)
    (a : L.layout.link (F.I.slot i) p) :
    (nearby K.m (F.code i)).testBit j = true := by
  obtain ⟨t,ht,rfl,v⟩ := F.near hj h
  rw [F.write ht a]
  exact neighborhood_bit K.m5 hj v

theorem window (i : Nat) (stuck : ∀ j, L.layout.Conflict (F.I.slot (i+1)) (F.J.slot j)) :
    Packing.Dense.blocked K.m (F.code (i+3)) (F.code (i+2)) (F.code (i+1)) (F.code i) = true := by
  apply full_window K.m5 (F.bound _) (F.bound _) (F.bound _) (F.bound _)
  intro j hj
  rcases stuck j with
    ⟨p,q,hp,link,hq⟩ | ⟨q,p,hq,link,hp⟩ | ⟨p,q,hp,meet,hq⟩
  · rcases hp with rfl|rfl
    · exact .inr (.inr (.inl (F.near_inc (i := i+1) hj hq link)))
    · exact .inr (.inl (F.near_inc (i := i+2) hj hq link))
  · have l := L.link_rev link
    rcases hp with (rfl|rfl)|rfl|rfl
    · exact .inr (.inr (.inl (F.near_inc (i := i+1) hj (.inl hq) l)))
    · exact .inr (.inl (F.near_inc (i := i+2) hj (.inl hq) l))
    · change L.layout.link (A.prev (A.next (F.I.slot i))) q at l
      rw [A.pn] at l
      exact .inr (.inr (.inr (F.hit_inc hj hq l)))
    · exact .inl (F.hit_inc (i := i+3) hj hq l)
  · have he : p.1 = K.a := L.layout.hit_own hp
    have hf : q.1 = K.b := L.layout.hit_own hq
    apply False.elim
    apply (L.rules K.high).meet_diff meet
    change (A.hue p.1).rank = (A.hue q.1).rank
    rw [K.hue (.inl he),K.hue (.inr hf)]

section
variable {D : Duo L} (H : D.panel.Numbering)

theorem sequence (anchor : H.linked 0 0) (stuck : ¬D.Free) : Sequence D.n D.m H.code :=
  ⟨D.panel.n5,H.start anchor,H.wrap,H.bound,fun _ _ => H.unique,
    fun i => H.join i (D.left (H.I.slot i) rfl),
    fun i => H.window i (fun _ => D.blocked stuck rfl rfl),H.dense D.right⟩

theorem accepted (anchor : H.linked 0 0) (stuck : ¬D.Free) :
    Extends D.m (H.word.length-1) [1] H.word.reverse := by
  rw [H.length]
  exact (H.sequence anchor stuck).accepted
end

#print axioms accepted
end Network.Net.Family.Panel.Numbering
