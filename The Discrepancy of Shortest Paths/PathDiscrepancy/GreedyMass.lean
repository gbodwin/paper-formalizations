import PathDiscrepancy.Normalized

/-! Second-moment estimate by choosing each sign after inspecting its
cross term. No probability axioms or estimates are needed. -/
namespace PathDiscrepancy.Residue
open Finset
variable {I X : Type*}

theorem add_choice (P : Finset I) (u v : I → ℤ) :
    ∃ b, (∑ i ∈ P, (u i + v i * sign b)^2) ≤
      (∑ i ∈ P, (u i)^2) + ∑ i ∈ P, (v i)^2 := by
  have eq : (∑ i ∈ P, (u i + v i * sign true)^2) + (∑ i ∈ P, (u i + v i * sign false)^2) =
      2*((∑ i ∈ P, (u i)^2) + ∑ i ∈ P, (v i)^2) := by
    rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    simp [sign]
    ring
  by_cases h : (∑ i ∈ P, (u i + v i * sign true)^2) ≤
      (∑ i ∈ P, (u i)^2) + ∑ i ∈ P, (v i)^2
  · exact ⟨true,h⟩
  exact ⟨false,by omega⟩

theorem greedy (P : Finset I) (u : I → ℤ) (a : I → X → ℤ) (S : Finset X) :
    ∃ c : X → Bool, (∑ i ∈ P, (u i + ∑ x ∈ S, a i x * sign (c x))^2) ≤
      (∑ i ∈ P, (u i)^2) + ∑ x ∈ S, ∑ i ∈ P, (a i x)^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simp⟩
  | @insert x S fresh ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨b,hb⟩ := add_choice P (fun i => u i + ∑ y ∈ S, a i y * sign (c y))
      (fun i => a i x)
    let d := fun y => if y = x then b else c y
    have step (i : I) : u i + ∑ y ∈ insert x S, a i y * sign (d y) =
        (u i + ∑ y ∈ S, a i y * sign (c y)) + a i x * sign b := by
      have rest : ∑ y ∈ S, a i y * sign (d y) = ∑ y ∈ S, a i y * sign (c y) := by
        apply sum_congr rfl
        intro y hy
        have ne : y ≠ x := by rintro rfl; contradiction
        simp [d,ne]
      rw [sum_insert fresh,rest,show d x = b by simp [d]]
      ring
    refine ⟨d,?_⟩
    simp only [step]
    rw [sum_insert fresh]
    exact hb.trans ((add_le_add_left hc _).trans_eq (by ring))

end PathDiscrepancy.Residue
