import Network.Actions

/-! Interpret the graph built from two polygons, a word of links and a
matching of same-side chords. -/
namespace Packing.Local
open Packing.Dense

variable {i j k n m s : Nat} {w : Word} {e d : Edge} {l : Graph}

theorem polygon_iff :
    e ∈ polygon n s ↔ ∃ i, i < n ∧ e = edge (s+i) (s+(i+1)%n) := by
  simp only [polygon,List.mem_map,List.mem_range]
  exact ⟨fun ⟨i,h,eq⟩ => ⟨i,h,eq.symm⟩,fun ⟨i,h,eq⟩ => ⟨i,h,eq.symm⟩⟩

theorem base_iff :
    e ∈ base m w ↔ (∃ i, i < w.length ∧ e = edge i ((i+1)%w.length)) ∨
      (∃ i, i < m ∧ e = edge (w.length+i) (w.length+(i+1)%m)) ∨
      (∃ i k, i < w.length ∧ w[i]? = some (k+1) ∧ e = edge i (w.length+k)) := by
  simp only [base,List.mem_append,polygon_iff,Nat.zero_add,or_assoc]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨t,i⟩,h,r⟩
    have eq : w[i]? = some t := List.mem_zipIdx_iff_getElem?.mp h
    have hi : i < w.length := (List.getElem?_eq_some_iff.mp eq).choose
    cases t with
    | zero => simp at r
    | succ k =>
      have he : (i,w.length+k) = e := by
        simpa [show w.length+(k+1)-1=w.length+k by omega] using r
      exact ⟨i,k,hi,eq,by rw [edge,if_pos (by omega),he]⟩
  · rintro ⟨i,k,hi,r,rfl⟩
    exact ⟨(k+1,i),List.mem_zipIdx_iff_getElem?.mpr r,
      by simp [edge,show i ≤ w.length+k by omega,show w.length+(k+1)-1=w.length+k by omega]⟩

theorem candidate_iff :
    e ∈ allowedChords m w ↔
      (e.1 < w.length + m ∧ loose w e.1 = true) ∧ (e.2 < w.length + m ∧ loose w e.2 = true) ∧
        e.1 < e.2 ∧ (e.1 < w.length ↔ e.2 < w.length) := by
  obtain ⟨a,b⟩ := e
  simp only [allowedChords,candidates,List.mem_flatMap,List.mem_filterMap,
    List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨i,hi,j,hj,ok⟩
    split at ok
    next h =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      exact ⟨hi,hj,h⟩
    next => contradiction
  · rintro ⟨ha,hb,h⟩
    exact ⟨a,ha,b,hb,if_pos h⟩

theorem apart_edges (h : ∀ i ∈ ends e, i ∈ ends d → False) : disjoint e d = true := by
  have left : touches d e.1 ≠ true := fun ht =>
    h _ (mem_ends.mpr (.inl rfl)) (touched.mp ht)
  have right : touches d e.2 ≠ true := fun ht =>
    h _ (mem_ends.mpr (.inr rfl)) (touched.mp ht)
  rw [disjoint,Bool.not_eq_true']
  exact Bool.or_eq_false_iff.mpr ⟨Bool.eq_false_iff.mpr left,Bool.eq_false_iff.mpr right⟩

/-- The predicate selects some candidates that are pairwise disjoint.
Duplicate candidates, if present, can be skipped. -/
theorem all_matchings (P : Edge → Prop)
    (apart : ∀ e d, P e → P d → e ≠ d → disjoint e d = true) (l : Graph) :
    ∃ ch ∈ matchings l, ∀ e, e ∈ ch ↔ e ∈ l ∧ P e := by
  induction l with
  | nil => exact ⟨[],by simp [matchings],by simp⟩
  | cons e l ih =>
    obtain ⟨ch,mem,all⟩ := ih
    rw [matchings]
    by_cases skip : ¬P e ∨ e ∈ ch
    · refine ⟨ch,List.mem_append.mpr (.inl mem),?_⟩
      intro t
      rw [all,List.mem_cons]
      have he := all e
      grind
    have pe := Classical.byContradiction (fun no => skip (.inl no))
    have new : e ∉ ch := fun h => skip (.inr h)
    refine ⟨e :: ch,List.mem_append.mpr (.inr ?_),?_⟩
    · refine List.mem_map.mpr ⟨ch,List.mem_filter.mpr ⟨mem,?_⟩,rfl⟩
      exact List.all_eq_true.mpr (fun d md => apart e d pe ((all d).mp md).2
        (fun eq => new (eq.symm ▸ md)))
    · intro t
      rw [List.mem_cons,all,List.mem_cons]
      grind

end Packing.Local
