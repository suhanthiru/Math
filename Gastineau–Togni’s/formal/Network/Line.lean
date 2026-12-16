import Network.Subcubic

/-! Check the line-graph convention directly. -/
namespace Network.Subcubic
variable {V E : Type} (G : Subcubic V E)

def Meet (e d : E) := ∃ x, e ∈ G.row x ∧ d ∈ G.row x

/-- Walks of exactly k steps in the simple line graph. -/
inductive Walk : Nat → E → E → Prop where
  | zero (e : E) : Walk 0 e e
  | step {n : Nat} {e d s : E} : Walk n e d → d ≠ s → G.Meet d s → Walk (n+1) e s

def Within (n : Nat) (e d : E) := ∃ k, k ≤ n ∧ G.Walk k e d

def LinePacking (f : Paint E) := G.Proper f ∧
  ∀ ⦃e d⦄, f e = none → f d = none → e ≠ d → ∀ k, G.Walk k e d → 4 ≤ k

variable {G} {x y z : V} {e d s : E} {n : Nat} {f : Paint E}

theorem Within.add (h : G.Within n e d) (m : G.Meet d s) : G.Within (n+1) e s := by
  obtain ⟨k,le,p⟩ := h
  by_cases eq : d = s
  · exact ⟨k,by omega,eq ▸ p⟩
  · exact ⟨_,Nat.succ_le_succ le,.step p eq m⟩

theorem nearby (i : e ∈ G.row x) (j : d ∈ G.row y) (h : G.Close x y) : G.Within 3 e d := by
  have start : G.Within 0 e e := ⟨0,Nat.le_refl _,.zero e⟩
  rcases h with rfl|⟨r,u,v,_⟩|⟨z,⟨r,a,b,_⟩,⟨t,c,w,_⟩⟩
  · exact ((start.add ⟨x,i,i⟩).add ⟨x,i,i⟩).add ⟨x,i,j⟩
  · exact ((start.add ⟨x,i,i⟩).add (d := e) (s := r) ⟨x,i,u⟩).add ⟨y,v,j⟩
  · exact ((start.add (s := r) ⟨x,i,a⟩).add (s := t) ⟨z,b,c⟩).add ⟨y,w,j⟩

theorem same_edge (a : e ∈ G.row x) (b : e ∈ G.row y) : x = y ∨ G.Adj x y :=
  (Classical.em (x = y)).imp_right fun ne => ⟨_,a,b,ne⟩

theorem two_steps (a : x = z ∨ G.Adj x z) (b : z = y ∨ G.Adj z y) : G.Close x y := by
  rcases a with rfl|a
  · exact b.imp_right Or.inl
  rcases b with rfl|b
  · exact .inr (.inl a)
  · exact .inr (.inr ⟨_,a,b⟩)

theorem short_walk (ne : e ≠ d) (h : G.Walk n e d) (le : n ≤ 3) :
    ∃ x y, e ∈ G.row x ∧ d ∈ G.row y ∧ G.Close x y := by
  cases h with
  | zero => contradiction
  | step h _ m =>
    obtain ⟨y,iy,j⟩ := m
    cases h with
    | zero => exact ⟨y,y,iy,j,.inl rfl⟩
    | step h _ m =>
      obtain ⟨z,iz,zs⟩ := m
      cases h with
      | zero => exact ⟨z,y,iz,j,(same_edge zs iy).imp_right Or.inl⟩
      | step h _ m =>
        obtain ⟨x,ix,xr⟩ := m
        cases h with
        | zero => exact ⟨x,y,ix,j,two_steps (same_edge xr iz) (same_edge zs iy)⟩
        | step => omega

theorem line_iff : G.LinePacking f ↔ G.Packing f := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    intro e d he hd ne x y i j close
    obtain ⟨k,le,w⟩ := nearby i j close
    have := h he hd ne k w
    omega
  · rintro ⟨p,h⟩
    refine ⟨p,?_⟩
    intro e d he hd ne k w
    by_cases b : 4 ≤ k
    · exact b
    obtain ⟨x,y,i,j,close⟩ := short_walk ne w (by omega)
    exact False.elim (h he hd ne i j close)

#print axioms line_iff
end Network.Subcubic
