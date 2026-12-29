import Spanning.RankDice

namespace Spanning.Shuffle
open Finset
variable {J X : Type} [DecidableEq J] [Fintype J]

theorem exchange (D : J → Finset X) (j : J) (live : (D j).Nonempty) (g : (J → X) → ℚ) :
    expectation (D j) (fun x => expectation (Fintype.piFinset D)
      (fun z => g (Function.update z j x))) = expectation (Fintype.piFinset D) g := by
  let E := D j ×ˢ Fintype.piFinset D
  let f := fun p : X × (J → X) => (p.2 j,Function.update p.2 j p.1)
  have inv (p) : f (f p) = p := by simp [f]
  have valid (p) (hp : p ∈ E) : f p ∈ E := by
    obtain ⟨a,b⟩ := mem_product.mp hp
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mp b j,Fintype.mem_piFinset.mpr ?_⟩
    intro i
    change Function.update p.2 j p.1 i ∈ D i
    by_cases eq : i = j
    · rwa [eq,Function.update_self]
    · rw [Function.update_of_ne eq]
      exact Fintype.mem_piFinset.mp b _
  have eq : (∑ p ∈ E, g (Function.update p.2 j p.1)) = ∑ p ∈ E, g p.2 := by
    refine sum_bij' (fun p _ => f p) (fun p _ => f p) valid valid
      (fun p _ => inv p) (fun p _ => inv p) (fun _ _ => rfl)
  unfold E at eq
  rw [sum_product,sum_product] at eq
  unfold expectation
  rw [Sampling.sum_rat_div,eq,← Sampling.sum_rat_div]
  exact constant live (expectation (Fintype.piFinset D) g)

end Spanning.Shuffle
