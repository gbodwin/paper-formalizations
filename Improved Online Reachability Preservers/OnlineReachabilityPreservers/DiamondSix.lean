import OnlineReachabilityPreservers.DiamondScale
import OnlineReachabilityPreservers.DiamondTrim

/-! Half-six cleaning with square-root logarithmic loss in 1 + n³p²/M⁴. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

theorem regularization_list_output_average_half_six_diamond (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (hn : 0<n) (hp : 0<p) (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ diamondRootLoss (diamondFactor n p M)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  let B := diamondFactor n p M
  by_cases small : M ≤ 20000 * max n p
  · exact regularization_list_output_average_of_linear_mass_with_factor (k := 6)
      true hn hp dense long (small.trans (Nat.mul_le_mul_right _ (show 20000 ≤ diamondRootLoss B by
        exact (show 20000 ≤ 25600 by decide).trans (Nat.le_mul_of_pos_right _ (by dsimp only [halfSixSqrtLoss]; positivity)))))
  have largeN : 20000*n ≤ M := by omega
  have largeP : 20000*p ≤ M := by omega
  let base := removeOppositeIntersections rows
  have sub := removeOppositeIntersections_sublist rows
  have nd (i) : (base i).Nodup := (sub i).nodup (ss i)
  have ok : HalfBridgeFree (Before base) 6 :=
    localOrderAdmissible_of_sublist (half := true) (k := 6) ss sub free
  have one : ∀ ⦃i j x y⦄, i ≠ j → x ∈ base i → x ∈ base j → y ∈ base i → y ∈ base j → x = y :=
    fun {_ _ _ _} diff a b c d => removeOppositeIntersections_unique ss free (by decide) diff a b c d
  let W := B*(M/p)
  have wide : M/p ≤ W := Nat.le_mul_of_pos_left _ (diamondFactor_pos ..)
  have pos : 0 < W := (Nat.div_pos long hp).trans_le wide
  have far := diamond_scale hn hp largeN largeP
    (farEnds_count nd ok (fun {_ _ _ _} h => one h) W (M/(20000*n)) (M/(20000*p)))
  obtain ⟨T,below,many,legal⟩ := diamond_select nd ok one
    (removeOppositeIntersections_mass ss free (by decide)) pos
    (by rw [← mul_assoc]; exact Nat.mul_div_le M _)
    (by rw [← mul_assoc]; exact Nat.mul_div_le M _) far
  have cost : p*W ≤ B*M := by
    rw [show p*W = B*(p*(M/p)) by unfold W; ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le ..)
  have budget : M ≤ p*W := by
    have raw := Nat.lt_mul_div_succ M hp
    rw [mul_add,mul_one] at raw
    have mid : p*1 ≤ p*(M/p) := Nat.mul_le_mul_left p (Nat.div_pos long hp)
    rw [mul_one] at mid
    have twice : M ≤ p*(2*(M/p)) := by rw [mul_left_comm]; omega
    exact twice.trans (Nat.mul_le_mul_left p (Nat.mul_le_mul_right _
      (show 2 ≤ B from (show 2 ≤ 20000*2*40000^2 by decide).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))))
  exact diamond_trim nd hp budget long wide cost
    (sum_le_sum fun i _ => (sub i).length_le) T below many legal

theorem regularization_literal_output_average_half_six_diamond (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ []) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6)
    (hn : 0<n) (hp : 0<p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (18*diamondRootLoss (diamondFactor n p M))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean :=
  regularization_list_output_average_distinct_of_indexed_with_retention (half := true) (k := 6)
    (retention := diamondRootLoss (diamondFactor n p (∑ i, (rows i).length)))
    rows distinct ne ss free (by decide) hn hp dense
    (regularization_list_output_average_half_six_diamond rows ss free hn hp dense)

end OnlineReachabilityPreservers.Detour
