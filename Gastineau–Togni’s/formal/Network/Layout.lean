import Network.Rank
import Selection.Finish

/-!
Interpret positions of the selection theorem as actual vertices of the
disjoint rings of a high family.
-/
namespace Network.Net.Family

open Selection
variable {V E C : Type} {G : Net V E} {S : G.State C} (A : Family S)

abbrev Slot := Σ i, (A.ring i).Pos
def node (p : A.Slot) := (A.ring p.1).v p.2
noncomputable def out (p : A.Slot) := (A.ring p.1).out p.2
def next (p : A.Slot) : A.Slot := ⟨p.1,(A.ring p.1).next p.2⟩
def prev (p : A.Slot) : A.Slot := ⟨p.1,(A.ring p.1).prev p.2⟩
def arc (p : A.Slot) := (A.ring p.1).arc p.2

theorem on_node (p : A.Slot) : (A.ring p.1).On (A.node p) := ⟨p.2,rfl⟩
theorem node_inj : Function.Injective A.node := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  have ij : i = j := A.owner (k := i) (l := j) (A.on_node ⟨i,p⟩)
    (show (A.ring j).On (A.node ⟨i,p⟩) from ⟨q,h.symm⟩)
  subst j
  exact congrArg (Sigma.mk i) ((A.ring i).inj h)

theorem has_arc (p : A.Slot) : (A.ring p.1).Has (A.arc p) := ⟨p.2,rfl⟩
theorem on_side (p : A.Slot) : (A.ring p.1).Side (A.node p) (A.node (A.next p)) :=
  (A.ring p.1).side p.2
theorem on_arm (p : A.Slot) : (A.ring p.1).Arm (A.node p) (A.out p) :=
  (A.ring p.1).arm p.2
theorem join (p : A.Slot) : G.Join (A.node p) (A.arc p) (A.node (A.next p)) :=
  (A.ring p.1).join p.2

@[simp] theorem np (p : A.Slot) : A.next (A.prev p) = p := by
  cases p
  simp [next,prev]
@[simp] theorem pn (p : A.Slot) : A.prev (A.next p) = p := by
  cases p
  simp [next,prev]

theorem walk_on (k : C) (i : (A.ring k).Pos) (n : Nat) :
    walk A.next n ⟨k,i⟩ = ⟨k,walk (A.ring k).next n i⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih]; rfl

theorem nx2 (p : A.Slot) : A.next (A.next p) ≠ p := by
  rintro h
  exact (A.ring p.1).nx2 p.2 (eq_of_heq (Sigma.mk.inj h).2)

theorem apart (p : A.Slot) :
    (A.ring p.1).Apart (A.node p) (A.node (A.next (A.next p))) :=
  ⟨fun h => A.nx2 p (A.node_inj h.symm),_,A.on_side p,A.on_side (A.next p)⟩

variable {A}

noncomputable def board (_long : A.Long) : Board A.Slot C where
  own := Sigma.fst
  rank k := (A.hue k).rank
  bound k := (A.hue k).bound
  point k := ⟨⟨k,(A.ring k).first⟩,rfl⟩
  next := A.next
  prev := A.prev
  pn := A.pn
  np := A.np
  onext _ := rfl
  orbit := by
    rintro ⟨k,i⟩ ⟨l,j⟩ h
    change k = l at h
    subst l
    obtain ⟨n,hn⟩ := (A.ring k).orbit i j
    exact ⟨n,by rw [A.walk_on,hn]⟩
  odd := by
    rintro ⟨k,i⟩
    obtain ⟨n,hn⟩ := (A.ring k).odd
    exact ⟨n,by rw [A.walk_on,←hn,(A.ring k).period]⟩
  len1 p := fun h => (A.on_side p).ne (congrArg A.node h.symm)
  len2 := A.nx2
  link p q := p.1 ≠ q.1 ∧ A.out p = A.node q
  meet p q := A.node p ≠ A.node q ∧ A.out p = A.out q
  mark p := G.Leaf (A.out p)

namespace Long
variable (L : A.Long) {p q u v : A.Slot}

noncomputable abbrev layout := board L

theorem link_arm (h : L.layout.link p q) : (A.ring p.1).Arm (A.node p) (A.node q) :=
  (show A.out p = A.node q from h.2) ▸ A.on_arm p

theorem link_rev (h : L.layout.link p q) : L.layout.link q p :=
  ⟨h.1.symm,(A.on_arm q).unique (A.other_arm (L.link_arm h) (A.on_node q))⟩

theorem direct (h : L.layout.link p q) : A.Direct p.1 (A.node p) q.1 :=
  ⟨h.1,A.node q,L.link_arm h,A.on_node q⟩

theorem shared (h : L.layout.meet p q) : A.Shared p.1 (A.node p) q.1 :=
  ⟨A.out p,A.node q,A.on_arm p,(show A.out p = A.out q from h.2).symm ▸ A.on_arm q,h.1⟩

theorem marked (h : L.layout.mark p) : A.Mark p.1 (A.node p) :=
  ⟨A.out p,A.on_arm p,h⟩

theorem adj (h : L.layout.Adj p q) : p.1 = q.1 ∧
    (A.ring p.1).Side (A.node p) (A.node q) := by
  rcases h with rfl | rfl
  · exact ⟨rfl,A.on_side _⟩
  · exact ⟨rfl,(A.on_side _).rev⟩

theorem two (h : L.layout.Two p q) : p.1 = q.1 ∧
    (A.ring p.1).Apart (A.node p) (A.node q) := by
  rcases h with rfl | rfl
  · exact ⟨rfl,A.apart _⟩
  · exact ⟨rfl,(A.apart _).rev⟩

theorem clean_next (adj : L.layout.Adj p q) (m : L.layout.mark p) :
    L.layout.Clean q := by
  obtain ⟨eq,s⟩ := L.adj adj
  have mark := L.marked m
  refine ⟨?_,?_,?_⟩
  · rintro ⟨u,h⟩
    exact mark.no_direct s (eq.symm ▸ L.direct h)
  · intro h
    exact mark.no_mark s (eq.symm ▸ L.marked h)
  · rintro ⟨u,h⟩
    exact mark.no_shared s (eq.symm ▸ L.shared h)

theorem clean_two (two : L.layout.Two p q) (m : L.layout.mark p) :
    ¬ L.layout.Linked q ∧ ¬ L.layout.mark q := by
  obtain ⟨eq,s⟩ := L.two two
  have mark := L.marked m
  constructor
  · rintro ⟨u,h⟩
    exact mark.two_direct s (eq.symm ▸ L.direct h)
  · intro h
    exact mark.no_two s (eq.symm ▸ L.marked h)

theorem transfer_rule (h : L.layout.Adj p q) (pu : L.layout.meet p u)
    (qv : L.layout.meet q v) (ne : u.1 ≠ v.1) {w : A.Slot} (uw : L.layout.Two u w) :
    ¬ L.layout.mark w ∧ ∀ z, L.layout.link w z → w.1 = u.1 ∧ z.1 = v.1 := by
  obtain ⟨eq,s⟩ := L.adj h
  obtain ⟨eo,ap⟩ := L.two uw
  have hu : (A.ring u.1).Arm (A.node u) (A.out p) :=
    (show A.out p = A.out u from pu.2).symm ▸ A.on_arm u
  have tr := transfer s (A.on_arm p) hu pu.1
    (show A.Shared p.1 (A.node q) v.1 from eq.symm ▸ L.shared qv) ne ap
  exact ⟨fun m => tr.1 (eo.symm ▸ L.marked m),
    fun _ l => ⟨eo.symm,tr.2 _ (eo.symm ▸ L.direct l)⟩⟩

theorem rules (opt : A.High) : L.layout.Rules := by
  constructor
  · exact fun h => L.link_rev h
  · exact fun h h' => A.node_inj (h.2.symm.trans h'.2)
  · exact fun h => h.1
  · intro p q h
    change (A.hue p.1).rank = 2
    rw [opt.direct (L.direct h)]
    rfl
  · intro p h eq
    have touch : A.Interacts p.1 := by
      rcases h with ⟨q,h⟩|⟨q,h⟩
      · exact ⟨_,_,.inl (L.direct h)⟩
      · exact ⟨_,_,.inr (L.shared h)⟩
    exact (A.ring p.1).nx3 (L _ touch) p.2 (eq_of_heq (Sigma.mk.inj eq).2)
  · exact fun h => ⟨h.1.symm,h.2.symm⟩
  · exact fun h eq => (L.shared h).hue (Hue.inj eq)
  · exact fun h h' ne => ⟨fun eq => ne (A.node_inj eq),h.2.trans h'.2⟩
  · rintro p ⟨q,h⟩
    exact ⟨fun ⟨_,l⟩ => (L.shared h).not_direct (L.direct l),
      fun m => (L.shared h).not_mark (L.marked m)⟩
  · exact fun m ⟨_,h⟩ => (L.marked m).not_direct (L.direct h)
  · exact fun h m => L.clean_next h m
  · exact fun h m => L.clean_two h m
  · rintro x y h ⟨_,l⟩ ⟨_,m⟩
    obtain ⟨eq,s⟩ := L.adj h
    exact (L.direct l).no_shared s (eq.symm ▸ L.shared m)
  · intro x y u v h l m
    rcases h with h | h
    · obtain ⟨eq,s⟩ := L.adj h
      exact (L.direct l).same_adj s (eq.symm ▸ L.direct m)
    · obtain ⟨eq,s⟩ := L.two h
      exact (L.direct l).same_two s (eq.symm ▸ L.direct m)
  · intro x y u v h p q
    obtain ⟨eq,s⟩ := L.adj h
    exact congrArg Hue.rank ((L.shared p).same_adj s (eq.symm ▸ L.shared q))
  · intro x y u v h p q low
    obtain ⟨eq,s⟩ := L.adj h
    exact opt.run L s (L.shared p) (eq.symm ▸ L.shared q) low
  · intro x y u v w h p q _ _ ne t
    have rule := L.transfer_rule h p q ne t
    exact ⟨rule.1,fun _ l => (rule.2 _ l).2⟩

#print axioms rules
end Long
end Network.Net.Family
