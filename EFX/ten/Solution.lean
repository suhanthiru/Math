/- End-to-end, conditional only on the executable test of a finite set
   of typed records. No assumption on the discovery code or the names of
   the patterns occurs here. -/
import Census
import Realize
open Ten.Semantics Ten.Exchange Ten.Source Ten.Rename Ten.Pattern
open Ten.Layout Ten.Inventory Ten.Progress
namespace Ten

abbrev File := State × List Line

/-- The replayer executes the two components separately so that the
   line lists can be released after each file. -/
def approved (docs : List File) : Bool :=
  docs.all (fun d => checks d.1 d.2) && coverage (docs.map Prod.fst)

theorem no_maximal {states : List State} (audit : coverage states = true)
    (validFiles : ∀ s, s ∈ states → ∃ ls, checks s ls = true)
    {w : Weights} {x : Allocation} (h : Maximal w x N) : False := by
  obtain ⟨v,y,m,free⟩ := Ten.Rename.normalize h
  obtain ⟨pred,part,a⟩ := incoming m free
  obtain ⟨s,hs,geo,ρ,pres⟩ := all_covered audit m a
  obtain ⟨ls,ok⟩ := validFiles s hs
  exact contradiction_from_case m free a geo pres ls ok

/-- A generic partial allocation always has a complete or strictly
    lexicographically improving EFX competitor. -/
theorem progress {docs : List File} (test : approved docs = true)
    (w : Weights) (hw : ∀ j, 0 ≤ w j) (hd : distinct (scores w))
    (x : Allocation) (hx : legal x = true) (ef : EFX (scores w) x) :
    ∃ y, Advance (scores w) N x y := by
  apply Classical.byContradiction
  intro fail
  have bad : terminal (scores w) x N := by
    intro y hy ey
    have nf : ¬ (filled y = true ∨ improves (scores w) x y N) :=
      fun a => fail ⟨y,hy,ey,a⟩
    refine ⟨?_,fun g => nf (.inr g)⟩
    cases e : filled y with
    | true => exact False.elim (nf (.inl e))
    | false => rfl
  have good : ∀ s, s ∈ docs.map Prod.fst → ∃ ls, checks s ls = true := by
    intro s hs
    obtain ⟨d,hd',rfl⟩ := List.mem_map.mp hs
    exact ⟨d.2,List.all_eq_true.mp (both test).1 d hd'⟩
  exact no_maximal (both test).2 good (w:=w) (x:=x) ⟨hw,hd,hx,ef,fun _ => Iff.rfl,bad⟩

/-- No positivity, genericity, or distinction between rows is assumed.
    The conclusion quantifies over all physical deletions including
    deletion of a zero-value good and comparison with one's own bundle. -/
theorem four_ten (docs : List File) (test : approved docs = true)
    (w : Weights) (hw : ∀ j, 0 ≤ w j) :
    ∃ x, legal x = true ∧ filled x = true ∧
      ∀ i, i ∈ N → ∀ j, j ∈ N → ∀ g, g ∈ items (x j) →
        scores w i (x j - g) ≤ scores w i (x i) := by
  obtain ⟨x,hx,full,ef⟩ := integer_solution
    (fun v hv hd y hy ey _ => progress test v hv hd y hy ey) w hw
  exact ⟨x,hx,full,fun i hi j hj => old_safe hw hx ef j hj i hi⟩

#print axioms no_maximal
#print axioms progress
#print axioms four_ten
end Ten
