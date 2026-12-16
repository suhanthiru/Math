import Network.Number
import Packing.Sequence

/-! A word from a pair of linked rings. -/
namespace Network.Net.Family.Panel
open Packing.Dense
variable {V E C : Type} {G : Net V E} {S : G.State C} {A : Family S} {L : A.Long}
  (K : Panel L)

abbrev n := (A.ring K.a).n
abbrev m := (A.ring K.b).n

theorem n5 : 5 ≤ K.n := K.long_left
theorem m5 : 5 ≤ K.m := K.long_right
theorem npos : 0 < K.n := Nat.lt_of_lt_of_le (by decide) K.n5
theorem mpos : 0 < K.m := Nat.lt_of_lt_of_le (by decide) K.m5

namespace Numbering
variable {K} (F : K.Numbering) {i j k : Nat}

def linked (i j : Nat) := L.layout.link (F.I.slot i) (F.J.slot j)

noncomputable def code (i : Nat) : Nat := by
  classical
  exact if h : ∃ j, j < K.m ∧ F.linked i j then Classical.choose h + 1 else 0

noncomputable def word : Word := (List.range K.n).map F.code

@[simp] theorem length : F.word.length = K.n := by simp [word]

theorem wrap (i : Nat) : F.code (K.n + i) = F.code i := by
  classical
  have h : F.linked (K.n+i) = F.linked i := by
    funext j
    unfold linked
    rw [F.I.period]
  unfold code
  simp only [h]

theorem read (h : F.code i ≠ 0) :
    ∃ j, j < K.m ∧ F.linked i j ∧ F.code i = j+1 := by
  classical
  have yes : ∃ j, j < K.m ∧ F.linked i j :=
    Classical.byContradiction (fun no => h (dif_neg no))
  obtain ⟨b,k⟩ := Classical.choose_spec yes
  exact ⟨_,b,k,dif_pos yes⟩

theorem write (hj : j < K.m) (h : F.linked i j) : F.code i = j+1 := by
  classical
  have yes : ∃ j, j < K.m ∧ F.linked i j := ⟨_,hj,h⟩
  obtain ⟨b,k⟩ := Classical.choose_spec yes
  have eq := F.J.inj b hj ((L.rules K.high).link_fun k h)
  exact (dif_pos yes).trans (congrArg (·+1) eq)

theorem value (_hj : j < K.m) (h : F.code i = j+1) : F.linked i j := by
  obtain ⟨k,_,link,eq⟩ := F.read (show F.code i ≠ 0 by omega)
  have same : k = j := by omega
  exact same ▸ link

theorem nonzero (h : L.layout.Linked (F.I.slot i)) : F.code i ≠ 0 := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨j,hj,rfl⟩ := F.J.all (K.target (p := F.I.slot i) rfl hq)
  rw [F.write hj hq]
  omega

theorem used (h : L.layout.Linked (F.J.slot j)) (hj : j < K.m) :
    ∃ i, i < K.n ∧ F.code i = j+1 := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨i,hi,rfl⟩ := F.I.all (K.back (p := F.J.slot j) rfl hq)
  exact ⟨i,hi,F.write hj (L.link_rev hq)⟩

theorem dense (hd : L.layout.Dense K.b) (j : Nat) (hj : j < K.m) :
    ∃ i, i < K.n ∧ (F.code i = j+1 ∨ F.code i = ((j+1)%K.m)+1) := by
  rcases hd (F.J.slot j) rfl with h|h
  · obtain ⟨i,hi,eq⟩ := F.used h hj
    exact ⟨i,hi,.inl eq⟩
  · have next : L.layout.Linked (F.J.slot ((j+1)%K.m)) := by rw [F.J.reduce]; exact h
    obtain ⟨i,hi,eq⟩ := F.used next (Nat.mod_lt _ K.mpos)
    exact ⟨i,hi,.inr eq⟩

theorem unique (hi : i < K.n) (hj : j < K.n) (h : F.code i ≠ 0)
    (eq : F.code i = F.code j) : i = j := by
  obtain ⟨l,hl,a,v⟩ := F.read h
  have b := F.value hl (eq.symm.trans v)
  exact F.I.inj hi hj ((L.rules K.high).link_fun (L.link_rev a) (L.link_rev b))

theorem pair (h : F.linked i j) (t : F.linked (i+1) k) :
    j ≠ k ∧ k ≠ (j+1)%K.m ∧ j ≠ (k+1)%K.m := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    have eq := (L.rules K.high).link_fun (L.link_rev t) (L.link_rev h)
    exact L.layout.len1 (F.I.slot i) eq
  · rintro rfl
    exact no_square K.ne (L.link_arm h) (L.link_arm t) (A.on_side _) (F.J.side j)
  · rintro rfl
    exact no_square K.ne (L.link_arm h) (L.link_arm t) (A.on_side _) (F.J.side k).rev

theorem join (i : Nat) (cover : L.layout.Linked (F.I.slot i) ∨ L.layout.Linked (F.I.slot (i+1))) : allowed K.m (F.code (i+1)) (F.code i) = true := by
  by_cases hi : F.code i = 0
  · have hj := F.nonzero (i := i+1) (cover.resolve_left (fun h => F.nonzero h hi))
    simp [allowed,hi,show F.code (i+1) ≠ 0 from hj]
  by_cases ht : F.code (i+1) = 0
  · simp [allowed,ht,Ne.symm hi]
  obtain ⟨j,hj,e,eq⟩ := F.read hi
  obtain ⟨k,hk,t,et⟩ := F.read ht
  obtain ⟨ne,jk,kj⟩ := F.pair e t
  have fwd : j+1 ≠ k := by
    intro h
    rw [h,Nat.mod_eq_of_lt hk] at jk
    contradiction
  have rev : k+1 ≠ j := by
    intro h
    rw [h,Nat.mod_eq_of_lt hj] at kj
    contradiction
  have end1 : j+1 = K.m → k ≠ 0 := by
    intro h
    rwa [h,Nat.mod_self] at jk
  have end2 : k+1 = K.m → j ≠ 0 := by
    intro h
    rwa [h,Nat.mod_self] at kj
  simp [allowed,eq,et]
  omega

theorem bound (i : Nat) : F.code i ≤ K.m := by
  by_cases h : F.code i = 0
  · omega
  obtain ⟨j,hj,_,eq⟩ := F.read h
  omega

theorem start (link : F.linked 0 0) : F.code 0 = 1 := F.write K.mpos link

end Numbering
end Network.Net.Family.Panel
