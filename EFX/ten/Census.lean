/- A coverage test requiring no correctness assumption about rotations,
   choice of a cycle, sorting of the complement, or filenames. -/
import Vectors
import Geometry
open Ten Ten.Semantics Ten.Pattern Ten.Source Ten.Rename Ten.Layout
namespace Ten.Inventory

abbrev OptionRow := State × List Names

def sameSize (s : State) (width : Four) (r : Names) : Bool :=
  r.good && N.all fun j => pop (s.old j) == width.atRow (r.direct.atRow j)

/-- Candidate pairs, filtered first by size only. Empty rows are discarded. -/
def options (ls : List State) (width : Four) : List OptionRow :=
  (ls.map (fun s => (s,suggestions.filter (sameSize s width)))).filter fun row =>
    !row.2.isEmpty

def suits (s : State) (orig mark : Four) (r : Names) : Bool :=
  N.all fun j =>
    if j < s.tags.size then
      let i := r.direct.atRow j
      (r.direct.atRow (s.prev j) == orig.atRow i) && (s.tags[j]! == mark.atRow i)
    else true

def witnessed (rows : List OptionRow) (orig mark : Four) : Bool :=
  rows.any fun row => row.2.any (suits row.1 orig mark)

def group (ls : List State) (width : Four) : Bool :=
  if total width ≤ 9 then
    let rows := options ls width
    all4 preds fun orig => all4 (counts width) (witnessed rows orig)
  else true

def coverage (ls : List State) : Bool :=
  ls.all geometry && all4 (fun _ => sizes) (group ls)

variable {ls : List State} {x : Allocation} {w : Weights} {π : List Nat}
variable {pred part : Nat → Nat}

theorem presented (audit : coverage ls = true)
    (hit : witnessed (options ls (widths x)) (vec pred) (vec (fun j => pop (part j))) = true) :
    ∃ s, s ∈ ls ∧ Geometry s ∧ ∃ ρ : Bij N, Presents s ρ x pred part := by
  obtain ⟨row,mem,usable⟩ := List.any_eq_true.mp hit
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
  obtain ⟨r,hr,fit⟩ := List.any_eq_true.mp usable
  have size := (List.mem_filter.mp hr).2
  let ρ := r.proved (both size).1
  refine ⟨s,hs,geometry_sound _ (List.all_eq_true.mp (both audit).1 _ hs),ρ,?_,?_,?_⟩
  · intro j hj
    have e : pop (s.old j) = (widths x).atRow (ρ.f j) :=
      (beq_iff_eq _ _).mp (List.all_eq_true.mp (both size).2 j hj)
    unfold widths at e
    rw [vec_ok _ (ρ.fwd _ hj)] at e
    exact e
  · intro j hj inCycle
    have e := List.all_eq_true.mp fit j hj
    simp only [if_pos inCycle] at e
    have eq : ρ.f (s.prev j) = (vec pred).atRow (ρ.f j) := (beq_iff_eq _ _).mp (both e).1
    exact eq.trans (vec_ok _ (ρ.fwd j hj))
  · intro j hj inCycle
    have e := List.all_eq_true.mp fit j hj
    simp only [if_pos inCycle] at e
    have eq : s.tags[j]! = (vec (fun k => pop (part k))).atRow (ρ.f j) :=
      (beq_iff_eq _ _).mp (both e).2
    exact eq.trans (vec_ok _ (ρ.fwd j hj))

theorem all_covered (audit : coverage ls = true) (h : Maximal w x π)
    (a : Arrows (scores w) x pred part) :
    ∃ s, s ∈ ls ∧ Geometry s ∧ ∃ ρ : Bij N, Presents s ρ x pred part := by
  obtain ⟨totalOK,within⟩ := width_bound h
  obtain ⟨f,t⟩ := arrows_mem h a
  have first : group ls (widths x) = true :=
    for_vec (both audit).2 (fun i => pop (x i)) within
  rw [group,if_pos totalOK] at first
  have second := for_vec first pred f
  exact presented audit (for_vec second (fun j => pop (part j)) t)

#print axioms all_covered
end Ten.Inventory
