import Network.Paint
import Network.Tripod
import Network.Embedding

/-!
Interpreting the unfilled positions. A listed pair of ports really
gives two edges of the host graph. This uses the induced graph on
the region and that the host vertices there are cubic.
-/
namespace Network.Net
open Packing.Local
variable {V E : Type} {G : Net V E} {R : V → Prop} {n : Nat} {g : Graph}
  {i j k : Nat} {f : Paint E} {x y z : V} {e d : E}

def Common (G : Net V E) (R : V → Prop) (f : Paint E) :=
  ∀ ⦃x e⦄, R x → G.I x e → ¬G.Interior R e → f e = some Hue.X

theorem exit_iff (i : G.I x e) (r : R x) :
    ¬G.Interior R e ↔ ∃ y, G.Join x e y ∧ ¬R y := by
  obtain ⟨y,j⟩ := G.other i
  refine ⟨fun h => ⟨y,j,fun t => h ?_⟩,?_⟩
  · intro z k
    rcases j.all k with rfl|rfl <;> assumption
  · rintro ⟨z,k,t⟩
    exact outer k.right t

namespace Chart
variable (D : G.Chart R n g)

def ExactEdges := ∀ ⦃i j⦄, i < n → j < n → edge i j ∈ g → G.Adj (D.v i) (D.v j)

def model (h : D.ExactEdges) : G.Model n g := ⟨D.v,D.inj,h⟩

def ListsPorts (ports : List Nat) :=
  ∀ ⦃i e⦄, i < n → G.I (D.v i) e → ¬G.Interior R e → i ∈ ports

theorem lists {ports : List Nat} (h : D.ExactEdges)
    (ok : ((List.range n).all fun i => ports.contains i || fullAt n g i) = true) :
    D.ListsPorts ports := by
  intro i e hi ix t
  have r := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  rw [Bool.or_eq_true,List.contains_iff_mem] at r
  refine r.resolve_right ?_
  intro fi
  obtain ⟨y,j,hy⟩ := (exit_iff ix (D.inside hi)).mp t
  obtain ⟨k,mk,hk⟩ := ((D.model h).saturated hi fi).2.2 y ⟨_,j⟩
  exact hy (hk ▸ D.inside (neighbor.mp mk).1)

theorem gate (hi : i < n) (two : (nbrs n g i).length = 2) :
    ∃ e, G.I (D.v i) e ∧ ¬G.Interior R e := by
  have bad (a b c : E) (st : G.Star (D.v i) a b c)
      (ra : G.Interior R a) (rb : G.Interior R b) (rc : G.Interior R c) : False := by
    have next : ∀ e, G.I (D.v i) e → G.Interior R e →
        ∃ j ∈ nbrs n g i, G.Join (D.v i) e (D.v j) := by
      intro e ie r
      obtain ⟨y,j⟩ := G.other ie
      obtain ⟨k,hk,rfl⟩ := D.cover (r _ j.right)
      exact ⟨k,neighbor.mpr ⟨hk,D.reflect hi hk ⟨_,j⟩⟩,j⟩
    obtain ⟨u,mu,ja⟩ := next a st.l ra
    obtain ⟨v,mv,jb⟩ := next b st.m rb
    obtain ⟨w,mw,jc⟩ := next c st.r rc
    have uv : u ≠ v := by rintro rfl; exact st.lm (ja.same jb)
    have uw : u ≠ w := by rintro rfl; exact st.lr (ja.same jc)
    have vw : v ≠ w := by rintro rfl; exact st.mr (jb.same jc)
    have nd : [u,v,w].Nodup := by simp [uv,uw,vw]
    have sub : [u,v,w] ⊆ nbrs n g i := by
      intro t ht
      simp at ht
      rcases ht with rfl|rfl|rfl <;> assumption
    have bound := (Lists.size nd sub).1
    rw [two] at bound
    contradiction
  apply Classical.byContradiction
  intro no
  have all : ∀ e, G.I (D.v i) e → G.Interior R e :=
    fun e ix => Classical.byContradiction (fun t => no ⟨e,ix,t⟩)
  apply (D.site.good (D.inside hi)).1
  intro e d u v
  apply Classical.byContradiction
  intro ne
  obtain ⟨s,st⟩ := G.star u v ne
  exact bad e d s st (all e u) (all d v) (all s st.r)

variable {D}

theorem ListsPorts.fits {ports : List Nat} (h : D.ListsPorts ports) (same : G.Common R f) :
    D.Fits f Palette.basic ports false := by
  intro i e hi ix t
  have m : i ∈ ports.zipIdx.map Prod.fst := by rw [List.zipIdx_map_fst]; exact h hi ix t
  obtain ⟨⟨_,j⟩,mem,rfl⟩ := List.mem_map.mp m
  exact ⟨j,mem,same (D.inside hi) ix t⟩

structure Gates (D : G.Chart R n g) (i j : Nat) (e d : E) : Prop where
  left : i < n
  right : j < n
  ne : i ≠ j
  first : G.I (D.v i) e
  second : G.I (D.v j) d
  outL : ¬G.Interior R e
  outR : ¬G.Interior R d
  ports : D.ListsPorts [i,j]

namespace Gates
variable (B : D.Gates i j e d)
include B

theorem distinct : D.v i ≠ D.v j := fun eq => B.ne (D.inj B.left B.right eq)

theorem edges : e ≠ d := by
  rintro rfl
  apply B.outL
  have join : G.Join (D.v i) e (D.v j) := ⟨B.first,B.second,B.distinct⟩
  intro x h
  rcases join.all h with rfl|rfl
  · exact D.inside B.left
  · exact D.inside B.right

theorem locate {s : E} (hk : k < n) (ix : G.I (D.v k) s) (t : ¬G.Interior R s) :
    (k = i ∧ s = e) ∨ (k = j ∧ s = d) := by
  have m := B.ports hk ix t
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact .inl ⟨rfl,D.site.single (D.inside hk) ix B.first t B.outL⟩
  · exact .inr ⟨rfl,D.site.single (D.inside hk) ix B.second t B.outR⟩

theorem only {s : E} (r : R x) (ix : G.I x s) (t : ¬G.Interior R s) :
    s = e ∨ s = d := by
  obtain ⟨k,hk,rfl⟩ := D.cover r
  exact (B.locate hk ix t).imp And.right And.right

theorem fits {P : Palette} (a : f e = some P.a) (b : f d = some P.b) :
    D.Fits f P [i,j] true := by
  intro k s hk ix t
  rcases B.locate hk ix t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨0,by simp,a⟩
  · exact ⟨1,by simp,b⟩

theorem tripod {l : E} (il : G.Interior R l) (has : ∃ x, G.I x l) :
    ∃ u v, ¬R u ∧ ¬R v ∧ G.Tripod R (D.v i) e d l u v (D.v j) := by
  obtain ⟨u,ju,ou⟩ := (exit_iff B.first (D.inside B.left)).mp B.outL
  obtain ⟨v,jv,ov⟩ := (exit_iff B.second (D.inside B.right)).mp B.outR
  obtain ⟨x,ix⟩ := has
  have uv : u ≠ v := by
    rintro rfl
    exact B.distinct (D.site.privateEnds (D.inside B.left) (D.inside B.right) ou ⟨_,ju⟩ ⟨_,jv⟩)
  have ri := D.inside B.left
  have rj := D.inside B.right
  refine ⟨u,v,ou,ov,⟨ri,?_,fun _ t => (D.site.good t).1,
    ⟨B.edges,fun eq => B.outL (eq.symm ▸ il),fun eq => B.outR (eq.symm ▸ il)⟩,
    ⟨uv,fun eq => ou (eq.symm ▸ rj),fun eq => ov (eq.symm ▸ rj)⟩,
    ⟨ju.ne.symm,fun eq => ov (eq.symm ▸ ri),B.distinct.symm⟩,
    ju.leg ri,jv.leg rj,il.leg ix rj,?_⟩⟩
  · intro y ry
    apply Classical.byContradiction
    intro no
    exact (D.site.good ry).1 (fun a _ ia => False.elim (no ⟨a,ia⟩))
  · intro y a z hy iy rz iz
    exact (B.only rz iz (outer iy hy)).imp_right Or.inl

end Gates
end Chart
end Network.Net
