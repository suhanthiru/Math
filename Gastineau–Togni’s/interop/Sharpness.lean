import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.Hall.Finite

/-!
# Sharpness of the fourth-class distance

A separate Mathlib proof of the infinite counterexample family for every
k ≥ 4 in Gastineau and Togni, Question 3.8. See Wiring.question_3_8.
Wiring.exact_counts formalizes both extremal counts. Wiring.bridgeless
and Wiring.prism_simple verify the remaining assertions for these examples.
No imports from the main packing theorem are needed.
-/
open SimpleGraph
noncomputable section
namespace Sharpness

/-!
The Petersen graph with one vertex removed, drawn on a hexagon.
Edges 0..5 are rim edges. Edge 6+i joins i to the port 6 + (i mod 3).
-/
abbrev Point := Fin 9
abbrev Edge := Fin 12
abbrev Port := Fin 3

def left (i : Edge) : Point := ⟨i.val % 6, by omega⟩
def right (i : Edge) : Point :=
  ⟨if i.val < 6 then (i.val + 1) % 6 else i.val % 3 + 6, by split <;> omega⟩
def port (p : Port) : Point := ⟨p.val + 6, by omega⟩

def touch (i j : Edge) : Bool :=
  left i == left j || left i == right j || right i == left j || right i == right j

def nextTo (u v : Point) : Bool :=
  (List.finRange 12).any fun i =>
    (left i == u && right i == v) || (left i == v && right i == u)

theorem edge_data : ∀ i, nextTo (left i) (right i) = true := by decide +kernel
theorem simple : ∀ i j, (left i = left j ∧ right i = right j) ∨
    (left i = right j ∧ right i = left j) → i = j := by decide +kernel
theorem symmetry : ∀ u v, nextTo u v = true → nextTo v u = true := by decide +kernel
theorem no_loop : ∀ u, nextTo u u = false := by decide +kernel
theorem ports : ∀ p q, port p = port q → p = q := by decide +kernel

/-- Exhaust all ordinary color assignments on one block, rejecting
same-color pairs exactly when the two internal edges touch. -/
def tryAll : List Edge → List (Edge × Fin 4) → Bool
  | [], _ => true
  | i :: todo, done => ([0,1,2] : List (Fin 4)).any fun c =>
    (done.all fun t => !touch i t.1 || c != t.2) && tryAll todo ((i,c)::done)

theorem complete (f : Edge → Fin 4)
    (h : ∀ i j, i ≠ j → touch i j = true → f i ≠ f j) (no : ∀ i, f i ≠ 3)
    (todo : List Edge) (done : List (Edge × Fin 4))
    (done_ok : ∀ x ∈ done, x.2 = f x.1)
    (apart : ∀ i ∈ todo, ∀ x ∈ done, i ≠ x.1)
    (nd : todo.Nodup) : tryAll todo done = true := by
  induction todo generalizing done with
  | nil => rfl
  | cons i todo ih =>
    rw [tryAll, List.any_eq_true]
    refine ⟨f i, (show ∀ x : Fin 4, x ≠ 3 → x ∈ ([0,1,2] : List (Fin 4)) by
      decide +kernel) (f i) (no i), ?_⟩
    dsimp only
    rw [Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro a ha
      rw [done_ok a ha]
      cases he : touch i a.1 with
      | false => rfl
      | true => simp [h i a.1 (apart i (by simp) a ha) he]
    · obtain ⟨hn,nd'⟩ := List.nodup_cons.mp nd
      refine ih _ ?_ ?_ nd'
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · rfl
        · exact done_ok a ha
      · intro j hj a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · intro eq
          exact hn ((show j = i from eq) ▸ hj)
        · exact apart j (.tail _ hj) _ ha

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ordinary_impossible (f : Edge → Fin 4)
    (ok : ∀ i j, i ≠ j → touch i j = true → f i = f j → f i = 3) :
    ∃ i, f i = 3 := by
  apply Classical.byContradiction
  intro bad
  have no : ∀ i, f i ≠ 3 := fun i h => bad ⟨i,h⟩
  have h : ∀ i j, i ≠ j → touch i j = true → f i ≠ f j :=
    fun i j ne t eq => no i (ok i j ne t eq)
  let order : List Edge := [0,5,6,1,7,2,8,3,9,4,10,11]
  have yes := complete f h no order [] (by simp) (by simp) (by decide +kernel)
  have neg : tryAll order [] = false := by decide +kernel
  rw [neg] at yes
  contradiction

/-- One more than the distance from the port to the nearer endpoint. -/
def weight (i : Edge) (p : Port) : Nat :=
  if right i = port p then 1 else
  if (List.finRange 12).any (fun j => touch i j && right j == port p) then 2 else 3

theorem weight_sum : ∀ i, weight i 0 + weight i 1 + weight i 2 = 7 := by decide +kernel

theorem routes : ∀ i p, (right i = port p ∧ weight i p = 1) ∨
    (∃ j, touch i j = true ∧ right j = port p ∧ weight i p = 2) ∨
    (∃ j k, touch i j = true ∧ touch j k = true ∧ right k = port p ∧
      weight i p = 3) := by decide +kernel

/-- Pair the 3t incidences without joining a block to itself. -/
structure Wiring (B : Type) where
  mate : B × Port → B × Port
  invol : ∀ x, mate (mate x) = x
  other : ∀ x, (mate x).1 ≠ x.1

namespace Wiring
variable {B : Type} (w : Wiring B)

def terminal (x : B × Port) : B × Point := (x.1, port x.2)
def join (u v : B × Point) : Prop :=
  ∃ p, u.2 = port p ∧ v = terminal (w.mate (u.1,p))

def graph : SimpleGraph (B × Point) where
  Adj u v := (u.1 = v.1 ∧ nextTo u.2 v.2 = true) ∨ w.join u v
  symm := by
    rintro ⟨x,u⟩ ⟨y,v⟩ (⟨eq,h⟩|⟨p,a,b⟩)
    · exact Or.inl ⟨eq.symm, symmetry _ _ h⟩
    · right
      change u = port p at a
      change (y,v) = terminal (w.mate (x,p)) at b
      rw [b]
      refine ⟨(w.mate (x,p)).2,rfl,?_⟩
      change (x,u) = terminal (w.mate (w.mate (x,p)))
      rw [w.invol, a]
      rfl
  loopless := by
    rintro x (⟨_,h⟩|⟨p,_,eq⟩)
    · rw [no_loop] at h
      contradiction
    · exact w.other (x.1,p) (congrArg (fun v : B × Point => v.1) eq.symm)

def internal (b : B) (i : Edge) : w.graph.edgeSet :=
  ⟨s((b,left i),(b,right i)), w.graph.mem_edgeSet.mpr (Or.inl ⟨rfl, edge_data i⟩)⟩

def link (x : B × Port) : w.graph.edgeSet :=
  ⟨s(terminal x,terminal (w.mate x)), w.graph.mem_edgeSet.mpr
    (Or.inr ⟨x.2, rfl, rfl⟩)⟩

theorem flip (x : B × Port) : w.link (w.mate x) = w.link x := by
  apply Subtype.ext
  change s(terminal (w.mate x), terminal (w.mate (w.mate x))) = _
  rw [w.invol, Sym2.eq_swap]
  rfl

theorem different {a b : B} (ne : a ≠ b) (i j : Edge) :
    w.internal a i ≠ w.internal b j := by
  intro eq
  have h : (a,left i) ∈ (w.internal b j : Sym2 (B × Point)) :=
    eq ▸ (show (a,left i) ∈ (w.internal a i : Sym2 (B × Point)) from Sym2.mem_mk_left _ _)
  change (a,left i) ∈ s((b,left j),(b,right j)) at h
  rcases Sym2.mem_iff.mp h with e|e <;> exact ne (congrArg Prod.fst e)

theorem distinct (b : B) {i j : Edge} (ne : i ≠ j) :
    w.internal b i ≠ w.internal b j := by
  intro eq
  have e : s((b,left i),(b,right i)) = s((b,left j),(b,right j)) :=
    congrArg Subtype.val eq
  apply ne
  apply simple
  simpa only [Sym2.eq_iff, Prod.mk.injEq, true_and] using e

theorem meet (b : B) {i j : Edge} (t : touch i j = true) :
    ∃ v : B × Point, v ∈ (w.internal b i : Sym2 (B × Point)) ∧
      v ∈ (w.internal b j : Sym2 (B × Point)) := by
  simp only [touch, Bool.or_eq_true, beq_iff_eq] at t
  change ∃ v, v ∈ s((b,left i),(b,right i)) ∧ v ∈ s((b,left j),(b,right j))
  rcases t with ((h|h)|h)|h
  · rw [h]; exact ⟨_, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  · rw [h]; exact ⟨_, Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  · rw [h]; exact ⟨_, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  · rw [h]; exact ⟨_, Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩

def Partial (f : w.graph.edgeSet → Fin 4) : Prop :=
  ∀ ⦃e d⦄, w.graph.lineGraph.Adj e d → f e = f d → f e = 3

theorem inside (f : w.graph.edgeSet → Fin 4) (h : w.Partial f) (b : B) :
    ∃ i, f (w.internal b i) = 3 :=
  ordinary_impossible (fun i => f (w.internal b i)) fun _ _ ne t =>
    h (lineGraph_adj_iff_exists.mpr ⟨w.distinct b ne, w.meet b t⟩)

/-- A walk of length bounded by n. This formulation does not require a
global connectivity hypothesis for intermediate triangle inequalities. -/
def Within (u v : w.graph.edgeSet) (n : Nat) : Prop :=
  ∃ p : w.graph.lineGraph.Walk u v, p.length ≤ n

theorem together {u v : w.graph.edgeSet}
    (h : ∃ z, z ∈ (u : Sym2 (B × Point)) ∧ z ∈ (v : Sym2 (B × Point))) :
    w.Within u v 1 := by
  classical
  by_cases e : u = v
  · subst v
    exact ⟨.nil, by simp⟩
  exact ⟨.cons (lineGraph_adj_iff_exists.mpr ⟨e,h⟩) .nil, by simp⟩

theorem compose {u v d : w.graph.edgeSet} {n m : Nat} (a : w.Within u v n)
    (b : w.Within v d m) : w.Within u d (n+m) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,k⟩ := b
  exact ⟨p.append q, by rw [Walk.length_append]; exact Nat.add_le_add h k⟩

theorem near (b : B) (p : Port) (i : Edge) :
    w.Within (w.internal b i) (w.link (b,p)) (weight i p) := by
  have step (j k : Edge) (h : touch j k = true) :
      w.Within (w.internal b j) (w.internal b k) 1 :=
    w.together (w.meet b h)
  have last (j : Edge) (h : right j = port p) :
      w.Within (w.internal b j) (w.link (b,p)) 1 := by
    apply w.together
    refine ⟨(b,right j),Sym2.mem_mk_right _ _,?_⟩
    rw [h]
    exact Sym2.mem_mk_left _ _
  rcases routes i p with ⟨h,eq⟩|⟨j,h,k,eq⟩|⟨j,l,h,k,t,eq⟩
  · rw [eq]; exact last i h
  · rw [eq]; exact w.compose (step i j h) (last j k)
  · rw [eq]; exact w.compose (step i j h) (w.compose (step j l k) (last l t))

theorem across (x : B × Port) (i j : Edge) :
    w.graph.lineGraph.dist (w.internal x.1 i) (w.internal (w.mate x).1 j) ≤
      weight i x.2 + weight j (w.mate x).2 := by
  obtain ⟨p,h⟩ := w.near x.1 x.2 i
  have y := w.near (w.mate x).1 (w.mate x).2 j
  change w.Within _ (w.link (w.mate x)) _ at y
  rw [w.flip] at y
  obtain ⟨q,k⟩ := y
  refine (dist_le (p.append q.reverse)).trans ?_
  rw [Walk.length_append, Walk.length_reverse]
  exact Nat.add_le_add h k

def spin (p : Port) : Port := ⟨(p.val+1)%3, by omega⟩
def back (p : Port) : Port := ⟨(p.val+2)%3, by omega⟩

def rotate : B × Port ≃ B × Port where
  toFun x := (x.1, spin x.2)
  invFun x := (x.1, back x.2)
  left_inv x := Prod.ext rfl ((show ∀ p, back (spin p) = p by decide +kernel) x.2)
  right_inv x := Prod.ext rfl ((show ∀ p, spin (back p) = p by decide +kernel) x.2)

def reverse : B × Port ≃ B × Port where
  toFun := w.mate
  invFun := w.mate
  left_inv := w.invol
  right_inv := w.invol

/-- Sum upper bounds on the two line-graph distances to every joining
edge. The sum around a block is seven, hence the mean over directed
links of the sum at their two ends is 14/3, strictly below five. -/
theorem average [Fintype B] [Nonempty B] (choice : B → Edge) :
    ∃ x : B × Port, weight (choice x.1) x.2 + weight (choice (w.mate x).1) (w.mate x).2 ≤ 4 := by
  classical
  let r : B × Port ≃ B × Port := rotate
  let q := w.reverse
  let f := fun x : B × Port => weight (choice x.1) x.2
  have total (x : B × Port) : f x + f (r x) + f (r (r x)) = 7 := by
    exact (show ∀ i p, weight i p + weight i (spin p) + weight i (spin (spin p)) = 7
      by decide +kernel) (choice x.1) x.2
  apply Classical.byContradiction
  intro bad
  have high (x : B × Port) : 5 ≤ f x + f (q x) :=
    Nat.lt_of_not_ge (fun h => bad ⟨x,h⟩)
  have tally (s : Finset (B × Port)) :
      5 * s.card ≤ (∑ x ∈ s, f x) + (∑ x ∈ s, f (q x)) ∧
      (∑ x ∈ s, f x) + (∑ x ∈ s, f (r x)) + (∑ x ∈ s, f (r (r x))) = 7 * s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s h ih =>
      rw [Finset.card_insert_of_notMem h, Finset.sum_insert h, Finset.sum_insert h,
          Finset.sum_insert h, Finset.sum_insert h]
      have x := total a
      have := high a
      omega
  have h := tally Finset.univ
  have eq : ∑ x, f (r (r x)) = ∑ x, f (r x) := r.sum_comp (fun y => f (r y))
  rw [q.sum_comp f, eq, r.sum_comp f, Finset.card_univ] at h
  have pos : 0 < Fintype.card (B × Port) := Fintype.card_pos
  omega

theorem close [Fintype B] [Nonempty B] (f : w.graph.edgeSet → Fin 4) (h : w.Partial f) :
    ∃ e d, e ≠ d ∧ f e = 3 ∧ f d = 3 ∧ w.graph.lineGraph.dist e d ≤ 4 := by
  let choice b := Classical.choose (w.inside f h b)
  have ok (b : B) : f (w.internal b (choice b)) = 3 := Classical.choose_spec (w.inside f h b)
  obtain ⟨x,s⟩ := w.average choice
  refine ⟨_,_,w.different (w.other x).symm (choice x.1) (choice (w.mate x).1),
    ok _, ok _, ?_⟩
  exact (w.across x _ _).trans s

def localSet (u : Point) := Finset.univ.filter (fun v => nextTo u v = true)

theorem degrees : ∀ u,
    ((∃ p, u = port p) ∧ (localSet u).card = 2) ∨
    ((∀ p, u ≠ port p) ∧ (localSet u).card = 3) := by decide +kernel

def label (b : B) : Point ↪ B × Point where
  toFun u := (b,u)
  inj' := fun _ _ h => congrArg Prod.snd h

theorem local_mem (b : B) (u : Point) (x : B × Point) :
    x ∈ (localSet u).map (label b) ↔ b = x.1 ∧ nextTo u x.2 = true := by
  obtain ⟨c,v⟩ := x
  simp [localSet,label,and_comm]

instance [DecidableEq B] : DecidableRel w.graph.Adj := by
  intro u v
  change Decidable ((u.1 = v.1 ∧ nextTo u.2 v.2 = true) ∨
    ∃ p, u.2 = port p ∧ v = terminal (w.mate (u.1,p)))
  infer_instance

theorem cubic [Fintype B] [DecidableEq B] : w.graph.IsRegularOfDegree 3 := by
  rintro ⟨b,u⟩
  rw [← card_neighborFinset_eq_degree]
  rcases degrees u with ⟨⟨p,rfl⟩,sz⟩|⟨unused,sz⟩
  · have eq : w.graph.neighborFinset (b,port p) =
        insert (terminal (w.mate (b,p))) ((localSet (port p)).map (label b)) := by
      ext x
      rw [mem_neighborFinset, Finset.mem_insert, local_mem]
      constructor
      · rintro (h|⟨q,h,g⟩)
        · exact Or.inr h
        · cases ports p q h
          exact Or.inl g
      · rintro (h|h)
        · exact Or.inr ⟨p,rfl,h⟩
        · exact Or.inl h
    have ne : terminal (w.mate (b,p)) ∉ (localSet (port p)).map (label b) :=
      fun h => w.other (b,p) ((local_mem _ _ _).mp h).1.symm
    rw [eq,Finset.card_insert_of_notMem ne,Finset.card_map,sz]
  · have eq : w.graph.neighborFinset (b,u) = (localSet u).map (label b) := by
      ext x
      rw [mem_neighborFinset, local_mem]
      exact ⟨fun h => h.elim id (fun ⟨p,a,_⟩ => (unused p a).elim), Or.inl⟩
    rw [eq,Finset.card_map,sz]

theorem local_walk (b : B) (u : Point) : w.graph.Reachable (b,0) (b,u) := by
  have one {i j : Point} (h : nextTo i j = true) :
      w.graph.Reachable (b,i) (b,j) :=
    (show w.graph.Adj (b,i) (b,j) from Or.inl ⟨rfl,h⟩).reachable
  have v1 := one (i := 0) (j := 1) (by decide)
  have v2 := v1.trans (one (j := 2) (by decide))
  have v3 := v2.trans (one (j := 3) (by decide))
  have v4 := v3.trans (one (j := 4) (by decide))
  have v5 := one (i := 0) (j := 5) (by decide)
  have v6 := one (i := 0) (j := 6) (by decide)
  have v7 := v1.trans (one (j := 7) (by decide))
  have v8 := v2.trans (one (j := 8) (by decide))
  have all : ∀ x : Point, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨
      x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by decide +kernel
  rcases all u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Reachable.refl _
  all_goals assumption

theorem jump (b : B) (p : Port) :
    w.graph.Reachable (b,0) ((w.mate (b,p)).1,0) := by
  have h : w.graph.Adj (b,port p) (terminal (w.mate (b,p))) := Or.inr ⟨p,rfl,rfl⟩
  exact ((w.local_walk b _).trans h.reachable).trans
    (w.local_walk (w.mate (b,p)).1 (port (w.mate (b,p)).2)).symm

/-- The base of the unbounded family is the prism of circumference n+3. -/
abbrev Column (n : Nat) := Fin (n + 3)
abbrev Base (n : Nat) := Column n × Bool

variable {n : Nat}

def forward (i : Column n) : Column n :=
  ⟨if i.val = n+2 then 0 else i.val+1, by split <;> omega⟩
def backward (i : Column n) : Column n :=
  ⟨if i.val = 0 then n+2 else i.val-1, by split <;> omega⟩

theorem bf (i : Column n) : backward (forward i) = i := by
  apply Fin.ext
  by_cases h : i.val = n+2
  · simp [backward, forward, h]
  · simp [backward, forward, h]

theorem fb (i : Column n) : forward (backward i) = i := by
  apply Fin.ext
  simp only [backward,forward]
  split_ifs <;> omega

theorem move (i : Column n) : forward i ≠ i := by
  intro h
  have a := congrArg Fin.val h
  simp only [forward] at a
  split at a <;> omega

def neighbor : Base n × Port → Base n × Port
  | ((i,b),p) => if p = 0 then ((forward i,b),1)
    else if p = 1 then ((backward i,b),0)
    else ((i,!b),2)

def prism (n : Nat) : Wiring (Base n) where
  mate := neighbor
  invol := by
    rintro ⟨⟨i,b⟩,p⟩
    have all : ∀ p : Port, p = 0 ∨ p = 1 ∨ p = 2 := by decide +kernel
    rcases all p with rfl|rfl|rfl <;> simp [neighbor, bf, fb]
  other := by
    rintro ⟨⟨i,b⟩,p⟩
    have neg : backward i ≠ i := by
      intro h
      exact move i ((congrArg forward h).symm.trans (fb i))
    have all : ∀ p : Port, p = 0 ∨ p = 1 ∨ p = 2 := by decide +kernel
    rcases all p with rfl|rfl|rfl <;> cases b <;> simp [neighbor, move, neg]

theorem connected (n : Nat) : (prism n).graph.Connected := by
  let w := prism n
  let o : Base n × Point := ((0,false),0)
  have along (i : Column n) : w.graph.Reachable o ((i,false),0) := by
    induction i using Fin.induction with
    | zero => exact Reachable.refl _
    | succ i ih =>
      have eq : forward (n := n) i.castSucc = i.succ := by
        apply Fin.ext
        change (if i.val = n+2 then 0 else i.val+1) = i.val+1
        rw [if_neg (Nat.ne_of_lt i.isLt)]
      have go : w.graph.Reachable ((i.castSucc,false),0)
          ((forward i.castSucc,false),0) :=
        w.jump (i.castSucc,false) 0
      rw [eq] at go
      exact ih.trans go
  have all (x : Base n × Point) : w.graph.Reachable o x := by
    rcases x with ⟨⟨i,b⟩,u⟩
    refine Reachable.trans ?_ (w.local_walk (i,b) u)
    cases b with
    | false => exact along i
    | true => exact (along i).trans (w.jump (i,false) 2)
  exact ⟨fun x y => (all x).symm.trans (all y)⟩

/-- Explicit arbitrarily large witnesses for Gastineau and Togni's
Question 3.8 at each k ≥ 4. The graph has 18(n+3) vertices. -/
theorem question_3_8 (n k : Nat) (hk : 4 ≤ k) :
    let G := (prism n).graph
    n < Fintype.card (Base n × Point) ∧ G.Connected ∧ G.IsRegularOfDegree 3 ∧
    ¬∃ f : G.edgeSet → Fin 4,
        (∀ ⦃e d⦄, G.lineGraph.Adj e d → f e = f d → f e = 3) ∧
        ∀ ⦃e d⦄, e ≠ d → f e = 3 → f d = 3 → k + 1 ≤ G.lineGraph.dist e d := by
  refine ⟨?_, connected n, (prism n).cubic, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  · rintro ⟨f,h,sep⟩
    obtain ⟨e,d,ne,a,b,le⟩ := (prism n).close f h
    have := sep ne a b
    omega

#print axioms close
#print axioms question_3_8
end Wiring
end Sharpness

/-! ## Resistance and the lower bound on pairs at distance four -/
namespace Sharpness.Wiring
variable {B : Type} (w : Wiring B)

/-- All edges are classified by the incidence description. -/
theorem edge_kind (d : w.graph.edgeSet) :
    (∃ b i, d = w.internal b i) ∨ (∃ x, d = w.link x) := by
  rcases d with ⟨e,h⟩
  induction e using Sym2.inductionOn with
  | _ u v =>
    rcases u with ⟨b,i⟩
    rcases v with ⟨c,j⟩
    rcases w.graph.mem_edgeSet.mp h with ⟨eq,a⟩|⟨p,e,g⟩
    · change b = c at eq
      subst c
      obtain ⟨z,_,m⟩ := List.any_eq_true.mp a
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at m
      left
      refine ⟨b,z,Subtype.ext ?_⟩
      change s((b,i),(b,j)) = s((b,left z),(b,right z))
      rcases m with ⟨r,t⟩|⟨r,t⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext rfl r.symm,Prod.ext rfl t.symm⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Prod.ext rfl t.symm,Prod.ext rfl r.symm⟩)
    · right
      refine ⟨(b,p),Subtype.ext ?_⟩
      change i = port p at e
      change (c,j) = terminal (w.mate (b,p)) at g
      change s((b,i),(c,j)) = s(terminal (b,p),terminal (w.mate (b,p)))
      rw [e,g]
      rfl

theorem unequal (x : B × Port) (b : B) (i : Edge) :
    w.link x ≠ w.internal b i := by
  intro eq
  have h : terminal x ∈ (w.internal b i : Sym2 (B × Point)) :=
    eq ▸ (show terminal x ∈ (w.link x : Sym2 (B × Point)) from Sym2.mem_mk_left _ _)
  have g : terminal (w.mate x) ∈ (w.internal b i : Sym2 (B × Point)) :=
    eq ▸ (show terminal (w.mate x) ∈ (w.link x : Sym2 (B × Point)) from Sym2.mem_mk_right _ _)
  have same (y : B × Port) (a : terminal y ∈ (w.internal b i : Sym2 (B × Point))) :
      y.1 = b := by
    change terminal y ∈ s((b,left i),(b,right i)) at a
    rcases Sym2.mem_iff.mp a with e|e <;> exact congrArg Prod.fst e
  exact w.other x ((same _ g).trans (same _ h).symm)

/-- Separation of distinct special edges in the original graph. -/
def Separated (f : w.graph.edgeSet → Fin 4) : Prop :=
  ∀ ⦃e d⦄, e ≠ d → f e = 3 → f d = 3 → 4 ≤ w.graph.lineGraph.dist e d

theorem short_routes : ∀ i j, ∃ r s,
    touch i r = true ∧ touch r s = true ∧ touch s j = true := by decide +kernel

theorem inside_dist (b : B) (i j : Edge) :
    w.graph.lineGraph.dist (w.internal b i) (w.internal b j) ≤ 3 := by
  obtain ⟨r,s,h,t,g⟩ := short_routes i j
  have step (k l : Edge) (a : touch k l = true) :
      w.Within (w.internal b k) (w.internal b l) 1 := w.together (w.meet b a)
  obtain ⟨p,hp⟩ := w.compose (step _ _ h) (w.compose (step _ _ t) (step _ _ g))
  exact (dist_le p).trans hp

theorem external (f : w.graph.edgeSet → Fin 4) (h : w.Partial f) (s : w.Separated f)
    (x : B × Port) : f (w.link x) ≠ 3 := by
  obtain ⟨i,a⟩ := w.inside f h x.1
  intro e
  have lo := s (w.unequal x x.1 i).symm a e
  obtain ⟨p,b⟩ := w.near x.1 x.2 i
  have hi := (dist_le p).trans b
  have : weight i x.2 ≤ 3 := by unfold weight; split_ifs <;> omega
  exact Nat.not_succ_le_self 3 (lo.trans (hi.trans this))

variable [Fintype B] [DecidableEq B]

def defects (f : w.graph.edgeSet → Fin 4) :=
  Finset.univ.filter (fun e => f e = 3)

omit [Fintype B] [DecidableEq B] in
theorem injection (c : B → Edge) :
    Function.Injective (fun b => w.internal b (c b)) := by
  intro a b e
  exact Classical.byContradiction fun ne => w.different ne _ _ e

theorem resistance_bound (f : w.graph.edgeSet → Fin 4) (h : w.Partial f) :
    Fintype.card B ≤ (w.defects f).card := by
  classical
  choose c hc using w.inside f h
  rw [← Finset.card_univ]
  exact Finset.card_le_card_of_injOn (fun b => w.internal b (c b))
    (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc b⟩) (w.injection c).injOn

theorem one_each (f : w.graph.edgeSet → Fin 4) (h : w.Partial f)
    (s : w.Separated f) : (w.defects f).card = Fintype.card B := by
  classical
  choose c hc using w.inside f h
  have eq : w.defects f = Finset.univ.image (fun b => w.internal b (c b)) := by
    ext d
    rw [defects,Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_,hd⟩
      rcases w.edge_kind d with ⟨b,i,rfl⟩ | ⟨x,rfl⟩
      · refine ⟨b,Finset.mem_univ _,?_⟩
        by_contra ne
        have := s ne (hc b) hd
        have := w.inside_dist b (c b) i
        omega
      · exact (w.external f h s x hd).elim
    · rintro ⟨b,_,rfl⟩
      exact ⟨Finset.mem_univ _,hc b⟩
  rw [eq, Finset.card_image_of_injective _ (w.injection c),Finset.card_univ]

#print axioms one_each
#print axioms resistance_bound

end Sharpness.Wiring

namespace Sharpness.Wiring
variable {B : Type} (w : Wiring B)

/-- Simple base, with at most one external edge to each other block. -/
def SimpleBase : Prop :=
  ∀ (b : B) (p q : Port), (w.mate (b,p)).1 = (w.mate (b,q)).1 → p = q

def acrossSum (c : B → Edge) (x : B × Port) : Nat :=
  weight (c x.1) x.2 + weight (c (w.mate x).1) (w.mate x).2

/-- Ordered pairs, so that an unordered pair contributes two. -/
def pairs [Fintype B] [DecidableEq B] (f : w.graph.edgeSet → Fin 4) :=
  (Finset.univ : Finset (w.graph.edgeSet × w.graph.edgeSet)).filter fun z =>
    z.1 ≠ z.2 ∧ f z.1 = 3 ∧ f z.2 = 3 ∧ w.graph.lineGraph.dist z.1 z.2 = 4

def tight [Fintype B] (c : B → Edge) :=
  Finset.univ.filter fun x => w.acrossSum c x = 4

theorem sum_rule [Fintype B] (c : B → Edge) :
    (∑ x, w.acrossSum c x) = 14 * Fintype.card B := by
  classical
  let f := fun x : B × Port => weight (c x.1) x.2
  let r : B × Port ≃ B × Port := rotate
  let q := w.reverse
  have total (x : B × Port) : f x + f (r x) + f (r (r x)) = 7 := by
    exact (show ∀ i p, weight i p + weight i (spin p) + weight i (spin (spin p)) = 7
      by decide +kernel) (c x.1) x.2
  have h (s : Finset (B × Port)) :
      (∑ x ∈ s, w.acrossSum c x) = (∑ x ∈ s, f x) + (∑ x ∈ s, f (q x)) ∧
      (∑ x ∈ s, f x) + (∑ x ∈ s, f (r x)) + (∑ x ∈ s, f (r (r x))) = 7 * s.card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.sum_insert ha,
          Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      have x := total a
      have : w.acrossSum c a = f a + f (q a) := rfl
      omega
  have u := h Finset.univ
  have eq : ∑ x, f (r (r x)) = ∑ x, f (r x) := r.sum_comp (fun y => f (r y))
  rw [q.sum_comp f,eq,r.sum_comp f,Finset.card_univ,Fintype.card_prod,
    show Fintype.card Port = 3 from Fintype.card_fin _] at u
  omega

theorem tight_lower [Fintype B] (c : B → Edge) (bound : ∀ x, 4 ≤ w.acrossSum c x) :
    Fintype.card B ≤ (w.tight c).card := by
  classical
  have h (s : Finset (B × Port)) : 5 * s.card ≤
      (∑ x ∈ s, w.acrossSum c x) + (s.filter (fun x => w.acrossSum c x = 4)).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha,Finset.filter_insert]
      have := bound a
      split
      · rw [Finset.card_insert_of_notMem (by simp [ha])]
        omega
      · omega
  have m := h Finset.univ
  rw [w.sum_rule,Finset.card_univ,Fintype.card_prod,show Fintype.card Port = 3
    from Fintype.card_fin _] at m
  unfold tight
  omega

def directedPair (c : B → Edge) (x : B × Port) :=
  (w.internal x.1 (c x.1),w.internal (w.mate x).1 (c (w.mate x).1))

theorem pair_injection (hs : w.SimpleBase) (c : B → Edge) :
    Function.Injective (w.directedPair c) := by
  rintro ⟨a,p⟩ ⟨b,q⟩ e
  have ab : a = b := by
    by_contra ne
    exact w.different ne _ _ (congrArg Prod.fst e)
  subst b
  have pq : p = q := by
    apply hs a
    by_contra ne
    exact w.different ne _ _ (congrArg Prod.snd e)
  rw [pq]

theorem many [Fintype B] [DecidableEq B] (hs : w.SimpleBase)
    (f : w.graph.edgeSet → Fin 4) (h : w.Partial f) (s : w.Separated f) :
    Fintype.card B ≤ (w.pairs f).card := by
  classical
  choose c hc using w.inside f h
  have bound (x : B × Port) := s (w.different (w.other x).symm (c x.1) (c (w.mate x).1))
    (hc _) (hc _)
  refine (w.tight_lower c (fun x => (bound x).trans (w.across x _ _))).trans ?_
  apply Finset.card_le_card_of_injOn (w.directedPair c) _ (w.pair_injection hs c).injOn
  intro x hx
  have eq := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.different (w.other x).symm _ _,
    hc _,hc _, Nat.le_antisymm ((w.across x _ _).trans eq.le) (bound x)⟩

#print axioms many

end Sharpness.Wiring

/-! ## Choosing rotations of the local coloring -/
namespace Sharpness.Wiring
variable {B : Type} (w : Wiring B)

/-- Choose a different external edge for each block. -/
def Outgoing (p : B → Port) : Prop :=
  ∀ x : B × Port, x.2 = p x.1 → (w.mate x).2 ≠ p (w.mate x).1

theorem outgoing [Fintype B] : ∃ p, w.Outgoing p := by
  classical
  let bundle := fun x : B × Port => ({x,w.mate x} : Finset (B × Port))
  let t := fun b : B => Finset.univ.image (fun p => bundle (b,p))
  have hall (s : Finset B) : s.card ≤ (s.biUnion t).card := by
    have small (u : Finset (Finset (B × Port))) (ok : ∀ x ∈ u, x.card ≤ 2) :
        (u.biUnion id).card ≤ 2 * u.card := by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a u h ih =>
        have k := ok a (Finset.mem_insert_self _ _)
        have l := ih (fun x hx => ok x (Finset.mem_insert_of_mem hx))
        have eq : (insert a u).biUnion id = a ∪ u.biUnion id := by
          ext v
          rw [Finset.mem_biUnion,Finset.mem_union,Finset.mem_biUnion]
          constructor
          · rintro ⟨z,hz,j⟩
            rcases Finset.mem_insert.mp hz with rfl|hz
            · exact Or.inl j
            · exact Or.inr ⟨z,hz,j⟩
          · rintro (m|⟨z,hz,j⟩)
            · exact ⟨a,Finset.mem_insert_self _ _,m⟩
            · exact ⟨z,Finset.mem_insert_of_mem hz,j⟩
        rw [Finset.card_insert_of_notMem h, eq]
        have up := Finset.card_union_le a (u.biUnion id)
        change (a ∪ u.biUnion id).card ≤ _
        omega
    have upper : ((s.biUnion t).biUnion id).card ≤ 2 * (s.biUnion t).card := by
      refine small _ ?_
      intro z hz
      obtain ⟨b,_,h⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
      unfold bundle
      rw [Finset.card_insert_of_notMem (fun h => w.other (b,p)
        (congrArg Prod.fst (Finset.mem_singleton.mp h).symm)),Finset.card_singleton]
    have sub : s ×ˢ (Finset.univ : Finset Port) ⊆ (s.biUnion t).biUnion id := by
      rintro ⟨b,p⟩ hp
      exact Finset.mem_biUnion.mpr ⟨bundle (b,p),Finset.mem_biUnion.mpr
        ⟨b,(Finset.mem_product.mp hp).1,Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩,
        Finset.mem_insert_self _ _⟩
    have lo := (Finset.card_le_card sub).trans upper
    rw [Finset.card_product,Finset.card_univ,show Fintype.card Port = 3
      from Fintype.card_fin _] at lo
    omega
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have spec (b : B) : ∃ p : Port, bundle (b,p) = f b := by
    obtain ⟨p,_,e⟩ := Finset.mem_image.mp (hf b)
    exact ⟨p,e⟩
  choose p hp using spec
  refine ⟨p,?_⟩
  rintro ⟨b,i⟩ hi he
  change i = p b at hi
  have eq : ((w.mate (b,i)).1,p (w.mate (b,i)).1) = w.mate (b,i) :=
    Prod.ext rfl he.symm
  apply w.other (b,i)
  change (w.mate (b,i)).1 = b
  apply inj
  rw [← hp,← hp,eq,← hi]
  simp only [bundle,w.invol,Finset.pair_comm]

/-- A rotated pattern with its unique farthest port at p. -/
def tile (p : Port) (i : Edge) : Fin 4 :=
  let j := (i.val + 7 - p.val) % 6
  if i.val < 6 then
    if j = 5 then 3 else if j % 2 = 0 then 0 else if j = 1 then 1 else 2
  else if j < 3 then 2 else 1

def rim (p : Port) : Edge := ⟨(p.val+4)%6, by omega⟩

theorem tile_rules :
    (∀ p i j, i ≠ j → touch i j = true → tile p i ≠ tile p j) ∧
    (∀ p i q, right i = port q → tile p i ≠ 0) ∧
    (∀ p i, tile p i = 3 ↔ i = rim p) ∧
    (∀ p q, weight (rim p) q = if q = p then 3 else 2) := by decide +kernel

theorem rim_info :
    (∀ p q, left (rim p) ≠ port q ∧ right (rim p) ≠ port q) ∧
    (∀ p i q, touch (rim p) i = true → right i = port q → q ≠ p) ∧
    (∀ i q, left i ≠ port q) := by decide +kernel

#print axioms outgoing
#print axioms tile_rules

end Sharpness.Wiring

/-! ## Exact distance and attainment -/
namespace Sharpness.Wiring
variable {B : Type} (w : Wiring B)

/-- Contact allows equality as well as adjacency in the line graph. -/
def Contact (d e : w.graph.edgeSet) : Prop :=
  ∃ v, v ∈ (d : Sym2 (B × Point)) ∧ v ∈ (e : Sym2 (B × Point))

theorem self_contact (d : w.graph.edgeSet) : w.Contact d d := by
  rcases d with ⟨e,h⟩
  induction e using Sym2.inductionOn with
  | _ u v => exact ⟨u, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

theorem forward_contact {d e : w.graph.edgeSet} (h : w.graph.lineGraph.Adj d e) :
    w.Contact d e :=
  (lineGraph_adj_iff_exists.mp h).2

theorem reverse_contact {d e : w.graph.edgeSet} (h : w.Contact d e) : w.Contact e d :=
  let ⟨v,a,b⟩ := h
  ⟨v,b,a⟩

theorem middle {d e : w.graph.edgeSet} (p : w.graph.lineGraph.Walk d e)
    (hp : p.length ≤ 4) :
    ∃ a m b, w.Contact d a ∧ w.Contact a m ∧ w.Contact e b ∧ w.Contact b m ∧
      (p.length = 4 ∨ m = a ∨ m = b) := by
  cases p with
  | nil =>
    exact ⟨d,d,d,w.self_contact _,w.self_contact _,w.self_contact _,w.self_contact _,
      Or.inr (Or.inl rfl)⟩
  | @cons _ a _ h q =>
    have ha := w.forward_contact h
    cases q with
    | nil => exact ⟨e,e,e,ha,w.self_contact _,w.self_contact _,w.self_contact _,
        Or.inr (Or.inl rfl)⟩
    | @cons _ v _ g r =>
      have hv := w.forward_contact g
      cases r with
      | nil => exact ⟨a,a,e,ha,w.self_contact _,w.self_contact _,w.reverse_contact hv,
          Or.inr (Or.inl rfl)⟩
      | @cons _ b _ k s =>
        have hb := w.forward_contact k
        cases s with
        | nil => exact ⟨a,a,v,ha,w.self_contact _,w.reverse_contact hb,w.reverse_contact hv,
            Or.inr (Or.inl rfl)⟩
        | @cons _ z _ l t =>
          have hz := w.forward_contact l
          cases t with
          | nil => exact ⟨a,v,b,ha,hv,w.reverse_contact hz,w.reverse_contact hb,Or.inl rfl⟩
          | cons _ _ => simp only [Walk.length_cons] at hp; omega

theorem in_block {b c : B} {i j : Edge} (h : w.Contact (w.internal b i) (w.internal c j)) :
    b = c ∧ touch i j = true := by
  obtain ⟨v,u,z⟩ := h
  change v ∈ s((b,left i),(b,right i)) at u
  change v ∈ s((c,left j),(c,right j)) at z
  simp only [touch, Bool.or_eq_true,beq_iff_eq]
  rcases Sym2.mem_iff.mp u with rfl|rfl <;>
    rcases Sym2.mem_iff.mp z with h|h <;> obtain ⟨rfl,e⟩ := Prod.mk.inj h <;> simp [e]

theorem touches_link {b : B} {i : Edge} {x : B × Port}
    (h : w.Contact (w.internal b i) (w.link x)) :
    (b = x.1 ∧ right i = port x.2) ∨
    (b = (w.mate x).1 ∧ right i = port (w.mate x).2) := by
  obtain ⟨v,u,z⟩ := h
  change v ∈ s((b,left i),(b,right i)) at u
  change v ∈ s(terminal x,terminal (w.mate x)) at z
  rcases Sym2.mem_iff.mp u with e|e
  · rcases Sym2.mem_iff.mp z with f|f
    · exact (rim_info.2.2 i x.2 (congrArg Prod.snd (e.symm.trans f))).elim
    · exact (rim_info.2.2 i (w.mate x).2 (congrArg Prod.snd (e.symm.trans f))).elim
  · rcases Sym2.mem_iff.mp z with f|f
    · exact Or.inl (Prod.mk.inj (e.symm.trans f))
    · exact Or.inr (Prod.mk.inj (e.symm.trans f))

theorem first_step {b : B} {p : Port} {a : w.graph.edgeSet}
    (h : w.Contact (w.internal b (rim p)) a) :
    ∃ i, a = w.internal b i ∧ touch (rim p) i = true := by
  rcases w.edge_kind a with ⟨c,i,rfl⟩|⟨x,rfl⟩
  · obtain ⟨rfl,t⟩ := w.in_block h
    exact ⟨i,rfl,t⟩
  · rcases w.touches_link h with ⟨_,e⟩|⟨_,e⟩
    · exact ((rim_info.1 p x.2).2 e).elim
    · exact ((rim_info.1 p (w.mate x).2).2 e).elim

theorem path_reach (conn : w.graph.Connected) (e d : w.graph.edgeSet) :
    w.graph.lineGraph.Reachable e d := by
  have point (a : w.graph.edgeSet) : ∃ x : B × Point, x ∈ (a : Sym2 (B × Point)) := by
    obtain ⟨x,h,_⟩ := w.self_contact a
    exact ⟨x,h⟩
  have same {a b : w.graph.edgeSet} {z : B × Point}
      (i : z ∈ (a : Sym2 (B × Point))) (j : z ∈ (b : Sym2 (B × Point))) :
      w.graph.lineGraph.Reachable a b := by
    obtain ⟨v,_⟩ := w.together (u := a) (v := b) ⟨z,i,j⟩
    exact ⟨v⟩
  obtain ⟨x,i⟩ := point e
  obtain ⟨y,j⟩ := point d
  obtain ⟨p⟩ := conn.preconnected x y
  induction p generalizing e with
  | nil => exact same i j
  | @cons x z y p _ ih =>
    let t : w.graph.edgeSet := ⟨s(x,z),w.graph.mem_edgeSet.mpr p⟩
    have hx : x ∈ (t : Sym2 (B × Point)) := Sym2.mem_mk_left _ _
    have hz : z ∈ (t : Sym2 (B × Point)) := Sym2.mem_mk_right _ _
    exact (same i hx).trans (ih t hz j)

theorem crosses (p : B → Port) {b c : B} (ne : b ≠ c)
    {a m d : w.graph.edgeSet}
    (u : w.Contact (w.internal b (rim (p b))) a) (v : w.Contact a m)
    (r : w.Contact (w.internal c (rim (p c))) d) (t : w.Contact d m) :
    m ≠ a ∧ m ≠ d ∧ ∃ x : B × Port, x.1 = b ∧ (w.mate x).1 = c ∧
      x.2 ≠ p b ∧ (w.mate x).2 ≠ p c := by
  obtain ⟨i,rfl,hi⟩ := w.first_step u
  obtain ⟨j,rfl,hj⟩ := w.first_step r
  rcases w.edge_kind m with ⟨s,k,rfl⟩|⟨x,rfl⟩
  · exact (ne ((w.in_block v).1.trans (w.in_block t).1.symm)).elim
  refine ⟨w.unequal x b i,w.unequal x c j,?_⟩
  rcases w.touches_link v with ⟨e,f⟩|⟨e,f⟩ <;>
    rcases w.touches_link t with ⟨g,h⟩|⟨g,h⟩
  · exact (ne (e.trans g.symm)).elim
  · exact ⟨x,e.symm,g.symm,rim_info.2.1 _ _ _ hi f,rim_info.2.1 _ _ _ hj h⟩
  · refine ⟨w.mate x,e.symm,?_,rim_info.2.1 _ _ _ hi f,?_⟩
    · rw [w.invol]; exact g.symm
    · rw [w.invol]; exact rim_info.2.1 _ _ _ hj h
  · exact (ne (e.trans g.symm)).elim

theorem crossing (conn : w.graph.Connected) (p : B → Port) {b c : B} (ne : b ≠ c) :
    let D := w.graph.lineGraph.dist (w.internal b (rim (p b))) (w.internal c (rim (p c)))
    D ≤ 4 → D = 4 ∧ ∃ x : B × Port, x.1 = b ∧ (w.mate x).1 = c ∧
      x.2 ≠ p b ∧ (w.mate x).2 ≠ p c := by
  intro D le
  have reach : w.graph.lineGraph.Reachable (w.internal b (rim (p b))) (w.internal c (rim (p c))) :=
    by
    exact path_reach w conn _ _
  obtain ⟨q,e⟩ := reach.exists_walk_length_eq_dist
  obtain ⟨a,m,d,u,v,r,t,h⟩ := w.middle q (by rw [e]; exact le)
  obtain ⟨ma,md,k⟩ := w.crosses p ne u v r t
  exact ⟨e.symm.trans (h.resolve_right (fun H => H.elim ma md)),k⟩

def paint (p : B → Port) (e : w.graph.edgeSet) : Fin 4 := by
  classical
  exact if h : ∃ z : B × Edge, e = w.internal z.1 z.2 then
    tile (p (Classical.choose h).1) (Classical.choose h).2
  else 0

theorem picked {b c : B} {i j : Edge} (eq : w.internal b i = w.internal c j) :
    b = c ∧ i = j := by
  have bc : b = c := Classical.byContradiction (fun ne => w.different ne _ _ eq)
  subst c
  exact ⟨rfl,Classical.byContradiction (fun ne => w.distinct b ne eq)⟩

@[simp] theorem inner_color (p : B → Port) (b : B) (i : Edge) :
    w.paint p (w.internal b i) = tile (p b) i := by
  unfold paint
  split
  · rename_i h
    obtain ⟨e,g⟩ := w.picked (Classical.choose_spec h)
    rw [← e,← g]
  · rename_i h
    exact (h ⟨(b,i),rfl⟩).elim

@[simp] theorem outer_color (p : B → Port) (x : B × Port) :
    w.paint p (w.link x) = 0 := by
  unfold paint
  split
  · rename_i h
    obtain ⟨z,a⟩ := h
    exact (w.unequal x _ _ a).elim
  · rfl

theorem special_tile (p : B → Port) (e : w.graph.edgeSet) :
    w.paint p e = 3 ↔ ∃ b, e = w.internal b (rim (p b)) := by
  constructor
  · rcases w.edge_kind e with ⟨b,i,rfl⟩|⟨x,rfl⟩
    · rw [inner_color,tile_rules.2.2.1]
      exact fun h => ⟨b,h ▸ rfl⟩
    · rw [outer_color]
      intro h
      contradiction
  · rintro ⟨b,rfl⟩
    rw [inner_color,tile_rules.2.2.1]

theorem link_unique {x y : B × Port} (h : w.Contact (w.link x) (w.link y)) :
    w.link x = w.link y := by
  obtain ⟨v,i,j⟩ := h
  change v ∈ s(terminal x,terminal (w.mate x)) at i
  change v ∈ s(terminal y,terminal (w.mate y)) at j
  have fromTerm {a b : B × Port} (e : v = terminal a) (f : v = terminal b) :
      w.link a = w.link b := by
    have g := e.symm.trans f
    exact congrArg w.link (Prod.ext (congrArg (@Prod.fst B Point) g) (ports _ _ (congrArg Prod.snd g)))
  rcases Sym2.mem_iff.mp i with e|e <;>
    rcases Sym2.mem_iff.mp j with f|f <;> simpa only [flip] using fromTerm e f

theorem good_paint (p : B → Port) : w.Partial (w.paint p) := by
  have diff {b : B} {i : Edge} {x : B × Port}
      (a : w.Contact (w.internal b i) (w.link x)) :
      w.paint p (w.internal b i) ≠ w.paint p (w.link x) := by
    rw [inner_color,outer_color]
    rcases w.touches_link a with ⟨_,e⟩|⟨_,e⟩
    · exact tile_rules.2.1 _ _ _ e
    · exact tile_rules.2.1 _ _ _ e
  intro e d adj eq
  obtain ⟨ne,h⟩ := lineGraph_adj_iff_exists.mp adj
  change w.Contact e d at h
  exfalso
  rcases w.edge_kind e with ⟨b,i,rfl⟩|⟨x,rfl⟩ <;>
    rcases w.edge_kind d with ⟨c,j,rfl⟩|⟨y,rfl⟩
  · obtain ⟨rfl,t⟩ := w.in_block h
    have n : i ≠ j := fun h => ne (congrArg (w.internal b) h)
    rw [inner_color,inner_color] at eq
    exact tile_rules.1 _ _ _ n t eq
  · exact diff h eq
  · exact diff (w.reverse_contact h) eq.symm
  · exact ne (w.link_unique h)

theorem spaced_paint (conn : w.graph.Connected) (p : B → Port) :
    w.Separated (w.paint p) := by
  intro d e ne a b
  obtain ⟨x,rfl⟩ := (w.special_tile p d).mp a
  obtain ⟨y,rfl⟩ := (w.special_tile p e).mp b
  have xy : x ≠ y := by rintro rfl; exact ne rfl
  exact Nat.le_of_not_gt fun gt =>
    (Nat.ne_of_lt gt) (w.crossing conn p xy (Nat.le_of_lt gt)).1

theorem rim_sum (p : B → Port) (out : w.Outgoing p) (x : B × Port) :
    w.acrossSum (rim ∘ p) x = 4 ∨ w.acrossSum (rim ∘ p) x = 5 := by
  simp only [acrossSum, Function.comp_apply, tile_rules.2.2.2]
  by_cases hx : x.2 = p x.1
  · rw [if_pos hx,if_neg (out x hx)]
    exact Or.inr rfl
  · rw [if_neg hx]
    split <;> decide

theorem tight_upper [Fintype B] (p : B → Port) (out : w.Outgoing p) :
    (w.tight (rim ∘ p)).card = Fintype.card B := by
  classical
  let c := rim ∘ p
  have h (s : Finset (B × Port)) : 5 * s.card =
      (∑ x ∈ s, w.acrossSum c x) + (s.filter (fun x => w.acrossSum c x = 4)).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha,Finset.filter_insert]
      have h : w.acrossSum c a = 4 ∨ w.acrossSum c a = 5 := w.rim_sum p out a
      split
      · rw [Finset.card_insert_of_notMem (by simp [ha])]
        omega
      · omega
  have m := h Finset.univ
  rw [w.sum_rule,Finset.card_univ,Fintype.card_prod,show Fintype.card Port = 3
    from Fintype.card_fin _] at m
  unfold tight
  change (Finset.univ.filter (fun x => w.acrossSum c x = 4)).card = _
  omega

theorem attained [Fintype B] [DecidableEq B] (conn : w.graph.Connected)
    (p : B → Port) (out : w.Outgoing p) :
    (w.pairs (w.paint p)).card ≤ Fintype.card B := by
  classical
  have sub : w.pairs (w.paint p) ⊆
      (w.tight (rim ∘ p)).image (w.directedPair (rim ∘ p)) := by
    rintro ⟨d,e⟩ h
    obtain ⟨_,ne,hd,he,eq⟩ := Finset.mem_filter.mp h
    obtain ⟨b,rfl⟩ := (w.special_tile p d).mp hd
    obtain ⟨c,rfl⟩ := (w.special_tile p e).mp he
    have bc : b ≠ c := by rintro rfl; exact ne rfl
    obtain ⟨_,x,f,g,i,j⟩ := w.crossing conn p bc eq.le
    subst b c
    refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    simp only [acrossSum,Function.comp_apply,tile_rules.2.2.2,if_neg i,if_neg j]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (w.tight_upper p out).le)

/-- For a simple base of order t every packing has t special edges.
There are at least t ordered pairs at distance exactly four, and both
bounds are attained at once. No partial coloring has fewer blanks. -/
theorem exact_counts [Fintype B] [DecidableEq B] (conn : w.graph.Connected)
    (hs : w.SimpleBase) :
    (∀ f, w.Partial f → Fintype.card B ≤ (w.defects f).card) ∧
    (∀ f, w.Partial f → w.Separated f →
      (w.defects f).card = Fintype.card B ∧ Fintype.card B ≤ (w.pairs f).card) ∧
    ∃ f, w.Partial f ∧ w.Separated f ∧ (w.defects f).card = Fintype.card B ∧
       (w.pairs f).card = Fintype.card B := by
  obtain ⟨p,hp⟩ := w.outgoing
  have h := w.good_paint p
  have s := w.spaced_paint conn p
  exact ⟨w.resistance_bound,fun f a b => ⟨w.one_each f a b,w.many hs f a b⟩,
    w.paint p,h,s,w.one_each _ h s,
    Nat.le_antisymm (w.attained conn p hp) (w.many hs _ h s)⟩

#print axioms exact_counts

end Sharpness.Wiring

/-! ## Bridgelessness of the prism examples -/
namespace Sharpness.Wiring
variable {B : Type} (w : Wiring B)

/-- Every edge of the nine-vertex block has a local four-step detour. -/
def via (i : Edge) : Point × Point × Point :=
  let u := i.val % 6
  let a : Point := ⟨u % 3 + 6, by omega⟩
  let b : Point := ⟨(u+3)%6, by omega⟩
  let c : Point := ⟨(u+2)%6, by omega⟩
  let d : Point := ⟨(u+1)%6, by omega⟩
  if i.val < 6 then (a,b,c) else (d,c,b)

def bypass (i : Edge) (a b : Point) : Bool :=
  nextTo a b && !((a == left i && b == right i) || (a == right i && b == left i))

theorem detour : ∀ i : Edge, bypass i (left i) (via i).1 = true ∧
    bypass i (via i).1 (via i).2.1 = true ∧
    bypass i (via i).2.1 (via i).2.2 = true ∧
    bypass i (via i).2.2 (right i) = true := by decide +kernel

theorem internal_not_bridge (b : B) (i : Edge) :
    ¬w.graph.IsBridge (w.internal b i : Sym2 (B × Point)) := by
  let e := s((b,left i),(b,right i))
  let K := w.graph.deleteEdges {e}
  have step {u v : Point} (h : bypass i u v = true) :
      K.Reachable (b,u) (b,v) := by
    simp only [bypass,Bool.and_eq_true] at h
    obtain ⟨a,g⟩ := h
    apply Adj.reachable
    refine deleteEdges_adj.mpr ⟨Or.inl ⟨rfl,a⟩,?_⟩
    intro z
    have eq : s((b,u),(b,v)) = s((b,left i),(b,right i)) := Set.mem_singleton_iff.mp z
    have pair : (u = left i ∧ v = right i) ∨ (u = right i ∧ v = left i) := by
      simpa only [Sym2.eq_iff,Prod.mk.injEq,true_and] using eq
    rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at g
  obtain ⟨a,f,g,h⟩ := detour i
  intro br
  exact br.2 ((step a).trans ((step f).trans ((step g).trans (step h))))

/-- Erasing an external edge keeps each entire block connected. -/
def without (x : B × Port) := w.graph.deleteEdges {(w.link x : Sym2 (B × Point))}

theorem room (x : B × Port) (b : B) (u : Point) :
    (w.without x).Reachable (b,0) (b,u) := by
  have one {i j : Point} (h : nextTo i j = true) :
      (w.without x).Reachable (b,i) (b,j) := by
    apply Adj.reachable
    refine deleteEdges_adj.mpr ⟨Or.inl ⟨rfl,h⟩,?_⟩
    intro hit
    have eq : s(terminal x,terminal (w.mate x)) = s((b,i),(b,j)) :=
      (Set.mem_singleton_iff.mp hit).symm
    rcases Sym2.eq_iff.mp eq with ⟨a,c⟩|⟨a,c⟩ <;> exact w.other x
      ((congrArg Prod.fst c).trans (congrArg Prod.fst a).symm)
  have v1 := one (i := 0) (j := 1) (by decide)
  have v2 := v1.trans (one (j := 2) (by decide))
  have v3 := v2.trans (one (j := 3) (by decide))
  have v4 := v3.trans (one (j := 4) (by decide))
  have v5 := one (i := 0) (j := 5) (by decide)
  have v6 := one (i := 0) (j := 6) (by decide)
  have v7 := v1.trans (one (j := 7) (by decide))
  have v8 := v2.trans (one (j := 8) (by decide))
  have all : ∀ x : Point, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨
      x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by decide +kernel
  rcases all u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Reachable.refl _
  all_goals assumption

theorem jump_avoiding (x y : B × Port) (ne : y ≠ x) (nq : y ≠ w.mate x) :
    (w.without x).Reachable (y.1,0) ((w.mate y).1,0) := by
  have inj : Function.Injective (@terminal B) := fun a b h =>
    Prod.ext (congrArg (@Prod.fst B Point) h) (ports _ _ (congrArg Prod.snd h))
  have step : (w.without x).Adj (terminal y) (terminal (w.mate y)) := by
    refine deleteEdges_adj.mpr ⟨Or.inr ⟨y.2,rfl,rfl⟩,?_⟩
    intro h
    have eq : s(terminal y,terminal (w.mate y)) = s(terminal x,terminal (w.mate x)) :=
      Set.mem_singleton_iff.mp h
    rcases Sym2.eq_iff.mp eq with ⟨e,_⟩|⟨e,_⟩
    · exact ne (inj e)
    · exact nq (inj e)
  exact ((w.room x y.1 (port y.2)).trans step.reachable).trans
    (w.room x (w.mate y).1 (port (w.mate y).2)).symm

theorem link_not_bridge (x : B × Port)
    (route : (w.without x).Reachable (x.1,0) ((w.mate x).1,0)) :
    ¬w.graph.IsBridge (w.link x : Sym2 (B × Point)) := by
  intro br
  exact br.2 (((w.room x x.1 (port x.2)).symm.trans route).trans
    (w.room x (w.mate x).1 (port (w.mate x).2)))

variable {m : ℕ}

theorem forward_face (i : Column m) (b : Bool) :
    ¬(prism m).graph.IsBridge
      ((prism m).link ((i,b),0) : Sym2 (Base m × Point)) := by
  let x : Base m × Port := ((i,b),0)
  have a := (prism m).jump_avoiding x ((i,b),2)
    (by simp [x]) (by simp [x,prism,neighbor])
  have d := (prism m).jump_avoiding x ((i,!b),0)
    (by cases b <;> simp [x]) (by simp [x,prism,neighbor])
  have g := (prism m).jump_avoiding x ((forward i,b),2)
    (by simp [x]) (by simp [x,prism,neighbor])
  exact (prism m).link_not_bridge x ((a.trans d).trans g.symm)

theorem upright_face (i : Column m) (b : Bool) :
    ¬(prism m).graph.IsBridge
      ((prism m).link ((i,b),2) : Sym2 (Base m × Point)) := by
  let x : Base m × Port := ((i,b),2)
  have a := (prism m).jump_avoiding x ((i,b),0)
    (by simp [x]) (by simp [x,prism,neighbor])
  have d := (prism m).jump_avoiding x ((forward i,b),2)
    (by simp [x,move]) (by simp [x,prism,neighbor,move])
  have g := (prism m).jump_avoiding x ((i,!b),0)
    (by simp [x]) (by simp [x,prism,neighbor])
  exact (prism m).link_not_bridge x ((a.trans d).trans g.symm)

theorem prism_external (x : Base m × Port) :
    ¬(prism m).graph.IsBridge ((prism m).link x : Sym2 (Base m × Point)) := by
  rcases x with ⟨⟨i,b⟩,p⟩
  have all : ∀ p : Port, p = 0 ∨ p = 1 ∨ p = 2 := by decide +kernel
  rcases all p with rfl|rfl|rfl
  · exact forward_face i b
  · rw [← flip]
    exact forward_face (backward i) b
  · exact upright_face i b

theorem bridgeless (m : Nat) : ∀ e, ¬(prism m).graph.IsBridge e := by
  intro e br
  rcases (prism m).edge_kind ⟨e,br.1⟩ with ⟨b,i,h⟩|⟨x,h⟩
  · exact (prism m).internal_not_bridge b i ((congrArg Subtype.val h) ▸ br)
  · exact prism_external x ((congrArg Subtype.val h) ▸ br)

theorem prism_simple (m : Nat) : (prism m).SimpleBase := by
  rintro ⟨i,b⟩ p q
  have neq : forward i ≠ backward i := by
    intro eq
    have h := congrArg Fin.val eq
    simp only [forward,backward] at h
    split_ifs at h <;> omega
  have all : ∀ p : Port, p = 0 ∨ p = 1 ∨ p = 2 := by decide +kernel
  rcases all p with rfl|rfl|rfl <;> rcases all q with rfl|rfl|rfl <;>
    cases b <;> simp [prism,neighbor,neq,Ne.symm neq]

#print axioms bridgeless
#print axioms prism_simple

end Sharpness.Wiring
