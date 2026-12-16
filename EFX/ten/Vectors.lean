/- Enumerating ordered vectors and checking candidate agent permutations. -/
import Layout
open Ten Ten.Semantics Ten.Rename Ten.Layout Ten.Source
namespace Ten.Inventory

structure Four where
  x₀ : Nat
  x₁ : Nat
  x₂ : Nat
  x₃ : Nat

def vec (f : Nat → Nat) : Four := ⟨f 0,f 1,f 2,f 3⟩

def Four.atRow (x : Four) (i : Nat) : Nat :=
  if i = 0 then x.x₀ else if i = 1 then x.x₁ else if i = 2 then x.x₂ else x.x₃

theorem vec_ok (f : Nat → Nat) {i : Nat} (hi : i ∈ N) : (vec f).atRow i = f i := by
  simp [N] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> rfl

def all4 (choices : Nat → List Nat) (test : Four → Bool) : Bool :=
  (choices 0).all fun a => (choices 1).all fun b =>
    (choices 2).all fun c => (choices 3).all fun d => test ⟨a,b,c,d⟩

theorem for_vec {choices : Nat → List Nat} {test : Four → Bool}
    (h : all4 choices test = true) (f : Nat → Nat) (mem : ∀ i, i ∈ N → f i ∈ choices i) :
    test (vec f) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    h _ (mem 0 (by decide))) _ (mem 1 (by decide))) _ (mem 2 (by decide))) _ (mem 3 (by decide))

structure Names where
  direct : Four
  inverse : Four

def Names.good (r : Names) := N.all fun i =>
  let f := r.direct.atRow
  let k := r.inverse.atRow
  decide (f i ∈ N) && (decide (k i ∈ N) && (k (f i) == i && f (k i) == i))

def Names.proved (r : Names) (ok : r.good = true) : Bij N :=
  ⟨r.direct.atRow,r.inverse.atRow,
   fun _ h => of_decide_eq_true (both (List.all_eq_true.mp ok _ h)).1,
   fun _ h => of_decide_eq_true (both (both (List.all_eq_true.mp ok _ h)).2).1,
   fun _ h => (beq_iff_eq _ _).mp (both (both (both (List.all_eq_true.mp ok _ h)).2).2).1,
   fun _ h => (beq_iff_eq _ _).mp (both (both (both (List.all_eq_true.mp ok _ h)).2).2).2⟩

/-- Only candidates. Their coverage and inverse maps are both checked. -/
def suggestions : List Names := (List.range 24).map fun i =>
  let a := ords[i]!
  let f : Four := vec fun j => a[j]!
  let k : Four := vec fun j => if a[0]! = j then 0 else if a[1]! = j then 1
                                else if a[2]! = j then 2 else 3
  ⟨f,k⟩

def sizes := [1,2,3,4,5,6]
def preds (i : Nat) := N.filter (fun t => t != i)
def counts (sz : Four) (i : Nat) := [0,1,2,3,4,5].filter (fun k => k < sz.atRow i)

def total (sz : Four) := sz.x₀ + sz.x₁ + (sz.x₂ + sz.x₃)
def widths (x : Allocation) := vec (fun j => pop (x j))

theorem width_bound {x : Allocation} {w : Weights} {π : List Nat}
    (h : Maximal w x π) :
    total (widths x) ≤ 9 ∧ ∀ i, i ∈ N → pop (x i) ∈ sizes := by
  have e := occ_nine h.valid (h.stop x h.valid h.old).1
  rw [occ_count h.valid] at e
  have p0 := Ten.Rename.nonempty h 0 (by decide)
  have p1 := Ten.Rename.nonempty h 1 (by decide)
  have p2 := Ten.Rename.nonempty h 2 (by decide)
  have p3 := Ten.Rename.nonempty h 3 (by decide)
  refine ⟨e,?_⟩
  intro i hi
  simp [N] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> simp [sizes] <;> omega

theorem arrows_mem {x : Allocation} {w : Weights} {π : List Nat}
    {pred part : Nat → Nat} (h : Maximal w x π) (a : Arrows (scores w) x pred part) :
    (∀ j, j ∈ N → pred j ∈ preds j) ∧
    (∀ j, j ∈ N → pop (part j) ∈ counts (widths x) j) := by
  constructor
  · intro j hj
    exact List.mem_filter.mpr ⟨(a j hj).agent,by simp [(a j hj).other]⟩
  · intro j hj
    have ht := (a j hj).small
    have hs := (width_bound h).2 j hj
    have le : pop (x j) ≤ 6 := by simp [sizes] at hs; omega
    apply List.mem_filter.mpr
    refine ⟨by simp; omega,decide_eq_true ?_⟩
    unfold widths
    rw [vec_ok _ hj]
    exact ht

#print axioms arrows_mem
end Ten.Inventory
