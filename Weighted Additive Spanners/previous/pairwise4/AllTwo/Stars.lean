import AllTwo.Tree
open Finset
namespace WA.Exec.Two
variable {V : Type} [LinearOrder V] [Fintype V]
local notation "n" => Fintype.card V

def adj (N : Network V) (x : V) := univ.filter fun y => s(x,y) ∈ N.E

theorem adj_eq (N : Network V) (x : V) : adj N x = nbr N.real.E x := by
  ext y
  simp [adj,Network.real]

def uncovered (N : Network V) (P R : Finset V) :=
  P.filter fun x => Disjoint R (adj N x)

def stars (N : Network V) (R : Finset V) : Ed V :=
  (uncovered N univ R).biUnion fun x => (adj N x).image fun y => s(x,y)

theorem uncovered_eq (N : Network V) (R : Finset V) :
    uncovered N univ R = missed N.real R := by
  ext x
  simp [uncovered,missed,adj_eq]

theorem stars_eq (N : Network V) (R : Finset V) :
    stars N R = starsAt N.real R := by
  unfold stars starsAt
  rw [uncovered_eq]
  ext e
  simp [adj_eq]

def trial (N : Network V) (R : Finset V) : Ed V := stars N R ∪ forest N R

/-- Correct stretch for every possible set of roots, including the empty set. -/
theorem trial_spec (N : Network V) (R : Finset V) :
    Spans N.real (trial N R) univ (2*N.real.W) := by
  unfold trial
  rw [stars_eq]
  obtain ⟨sub,_,tr⟩ := forest_spec N R
  refine ⟨union_subset (star_sub N.real R) sub,?_⟩
  rintro ⟨x,y⟩ _ reach
  obtain ⟨i,X,T,p⟩ := geodesic (starsAt N.real R) (G := N.real) (x := x) (y := y) reach
  by_cases hi : i = 0
  · subst i
    exact (p.zero.mono subset_union_left).weaken (by simp; linarith [N.real.nonneg])
  obtain ⟨u,v,_,_,hu,_,e,ne,_⟩ := p.first (by omega)
  obtain ⟨r,hr,er⟩ := star_hit e ne
  exact (viaTree (tr r hr) p hu er).mono subset_union_right

def limit (V : Type) [Fintype V] := 2*Fintype.card V*degree (Fintype.card V)

omit [LinearOrder V] in
theorem power_bound (m : ℕ) (h : m ≤ limit V) :
    m^2 ≤ (4*n)^2*n := by
  apply (Nat.pow_le_pow_left h 2).trans
  unfold limit
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ (degree_bounds n).2).trans (by apply le_of_eq; ring)

end WA.Exec.Two
