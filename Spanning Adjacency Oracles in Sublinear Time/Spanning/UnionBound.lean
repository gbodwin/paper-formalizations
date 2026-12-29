import Spanning.Family
import Spanning.SmallEdges

namespace Spanning.Multi
open Finset Color
variable {I : Type} [Fintype I] [DecidableEq I]
  {n δ r j : ℕ} {G : Graph (Vertex n)} {m : Mode} {ell : I → ℕ} {u : I → Choices n}

/-- The below-cutoff branch is empty for a larger actual minimum
degree. Otherwise δ is the rounded-up square or cube root. -/
def Cutoff (G : Graph (Vertex n)) (m : Mode) (δ : ℕ) :=
  (∀ v, δ ≤ deg G v) ∨
    match m with
    | .three => (δ-1)^2 ≤ n
    | .five => (δ-1)^3 ≤ n

theorem low_cost (s : Simple G) (cut : Cutoff G m δ) (r : ℕ) :
    r * power m δ * (smallEdges G δ).card ≤ 4*r*n^2 := by
  rcases cut with a|a
  · rw [no_small a,card_empty,Nat.mul_zero]
    exact Nat.zero_le _
  have c : power m δ * (δ-1) ≤ 4*n := by
    by_cases p : δ ≤ 1
    · rw [Nat.sub_eq_zero_of_le p,Nat.mul_zero]
      exact Nat.zero_le _
    have d : δ ≤ 2*(δ-1) := by omega
    cases m with
    | three =>
      change (δ-1)^2 ≤ n at a
      change δ*(δ-1) ≤ 4*n
      have := Nat.mul_le_mul_right (δ-1) d
      linarith
    | five =>
      change (δ-1)^3 ≤ n at a
      change δ^2*(δ-1) ≤ 4*n
      have := Nat.mul_le_mul_right (δ-1) (Nat.mul_le_mul d d)
      linarith
  apply le_trans (Nat.mul_le_mul_left _ (small_size s δ))
  have := Nat.mul_le_mul_left (r*n) c
  linarith

def totalBudget (m : Mode) (n δ r j k : ℕ) :=
  4*r*n^2 + k*budget m n δ r j

theorem total_size (s : Simple G) (cut : Cutoff G m δ) (jp : 0 < j)
    (le : ∀ i, ell i ≤ n) (lo : ∀ i, δ ≤ 2*ell i)
    (leg : u ∈ productSpace G ell r j) (ok : u ∉ excludedRuns G m ell r j) :
    r * power m δ * (output G m ell δ r j u).card ≤ totalBudget m n δ r j (Fintype.card I) := by
  let sets := fun i => (bucket G m (ell i) r j (u i)).output (ell i)
  have incl : output G m ell δ r j u ⊆ smallEdges G δ ∪ univ.biUnion sets := by
    intro e he
    obtain ⟨g,l|⟨i,h⟩⟩ := mem_filter.mp he
    · exact mem_union_left _ (mem_filter.mpr ⟨g,l⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨g,h⟩⟩)
  apply le_trans (Nat.mul_le_mul_left _ ((card_le_card incl).trans (card_union_le ..)))
  rw [Nat.mul_add,totalBudget]
  apply Nat.add_le_add (low_cost s cut r)
  rw [← card_univ]
  apply finite_union
  intro i _
  exact scale_size s (Fintype.mem_piFinset.mp leg i) (outside leg ok i) jp (le i) (lo i)

end Spanning.Multi
