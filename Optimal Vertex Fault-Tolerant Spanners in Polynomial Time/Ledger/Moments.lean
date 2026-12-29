import PolynomialVFT.Cost
noncomputable section
namespace PolynomialVFT.Ledger
open Finset
attribute [local instance] Classical.propDecidable
variable {V : Type} [DecidableEq V] [Fintype V] {f : ℕ} [NeZero f]

/-- Exact second moment of the number of sampled vertices with
probability 1/(2f), with both denominators cleared. -/
theorem moment (V : Type) [DecidableEq V] [Fintype V] (f : ℕ) [NeZero f] :
    (2*f)^2 * (∑ r : Draw V f, (sample r).card^2) =
      Fintype.card V * (2*f+(Fintype.card V-1)) * Fintype.card (Draw V f) := by
  let S := sample (V:=V) (f:=f)
  have hh (u : V) (_ : u ∈ univ) : (2*f)^2 * mass S {u} =
      (2*f+(Fintype.card V-1))*Fintype.card (Draw V f) := by
    rw [mass,← add_sum_erase _ _ (mem_univ u),mul_add,mul_sum]
    have hd : (2*f)^2*co S (insert u {u}) = 2*f*Fintype.card (Draw V f) := by
      rw [insert_eq_of_mem (by simp : u ∈ ({u} : Finset V)),pow_two,mul_assoc]
      exact congrArg (fun x => 2*f*x) (by simpa [co,S] using joint_prob (f:=f) ({u} : Finset V))
    rw [hd]
    have ho : ∀ v ∈ univ.erase u, (2*f)^2*co S (insert v {u}) = Fintype.card (Draw V f) := by
      intro v hv
      have hvu := (mem_erase.mp hv).1
      have h := joint_prob (f:=f) (insert v ({u} : Finset V))
      rw [card_insert_of_notMem (by simpa),card_singleton] at h
      exact h
    rw [sum_congr rfl ho,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,add_mul]
  rw [← squares,mul_sum,sum_congr rfl hh,sum_const,smul_eq_mul,card_univ,← mul_assoc]

theorem bounded_moment (hn : f ≤ Fintype.card V) :
    (2*f)^2 * (∑ r : Draw V f, (sample r).card^2) ≤
      3*(Fintype.card V)^2 * Fintype.card (Draw V f) := by
  rw [moment]
  apply Nat.mul_le_mul_right
  nlinarith only [Nat.mul_le_mul_left (Fintype.card V)
    (by omega : 2*f+(Fintype.card V-1) ≤ 3*Fintype.card V)]

/-- No uniform constant for every binomial law. A single trial with
probability 1/(2f) has second moment equal to its mean. -/
theorem rare_trial (C : ℕ) :
    ∃ f : ℕ, ∃ _ : NeZero f,
      C*(Fintype.card Unit)^2 * Fintype.card (Draw Unit f) <
        (2*f)^2 * (∑ r : Draw Unit f, (sample r).card^2) := by
  let f := C+1
  let i : NeZero f := ⟨by unfold f;omega⟩
  refine ⟨f,i,?_⟩
  rw [moment]
  apply (Nat.mul_lt_mul_right Fintype.card_pos).mpr
  simp only [Fintype.card_unit,f]
  omega

end PolynomialVFT.Ledger
