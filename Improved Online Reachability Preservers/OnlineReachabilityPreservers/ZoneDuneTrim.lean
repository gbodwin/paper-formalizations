import OnlineReachabilityPreservers.ZoneDunePaid

/-! Select blocks using their lengths before crossing erasure. Deletion on the selected blocks costs at most the complete crossing count. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Dune
open Finset
open Fork Ledger ShortFull OnlineReachabilityPreservers.Span
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}

theorem trim (ss : ∀ i, (rows i).Nodup) (pos : 0 < W) (m : 0 < M)
    (initial : Share n s M (∑ i, (rows i).length))
    (cap : 31*M ≤ 8*(W*p)) (upper : (∑ i, (rows i).length) ≤ M)
    (pieces : ListBlockIndex rows W → List (Fin n))
    (sub : ∀ i, (pieces i).Sublist (splitListPaths rows W i))
    (eq : (∑ i, (pieces i).length) + K = ∑ i, (rows i).length)
    (charge : 1000*K ≤ M) :
    ∃ B : Finset (ListBlockIndex rows W), B.card ≤ p ∧
      Paid n s M (∑ i ∈ B, (pieces i).length) := by
  classical
  let weight (i : ListBlockIndex rows W) := (splitListPaths rows W i).length
  have size : (∑ i, weight i) = ∑ i, (rows i).length := splitListPaths_size rows ss W
  obtain ⟨F,filled,rem⟩ := splitListPaths_full_block_profile rows ss pos
  have fits : (∑ i, weight i) ≤ W*p := by omega
  obtain ⟨B,ok,debit⟩ := trim_full_weight_blocks_quadratic weight F pos filled
    (rem.trans (Fintype.card_fin p)).le fits
  let d := ∑ i ∈ univ \ B, weight i
  have cost : 4*(W*p)*d ≤ (∑ i, (rows i).length)^2 := by rw [← size];exact debit
  have lost : (∑ i, (rows i).length) ≤ (∑ i ∈ B, (pieces i).length) + d + K := by
    have le : (∑ i ∈ univ \ B, (pieces i).length) ≤ d :=
      sum_le_sum fun i _ => (sub i).length_le
    rw [← sum_sdiff (subset_univ B)] at eq
    omega
  have loss : 31*M*d ≤ 2*(∑ i, (rows i).length)^2 := calc
    _ ≤ 8*(W*p)*d := Nat.mul_le_mul_right _ cap
    _ = 2*(4*(W*p)*d) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ cost
  exact ⟨B,ok,paid m upper initial lost loss charge⟩

end OnlineReachabilityPreservers.Detour.Dune
