import OnlineReachabilityPreservers.HalfSixGroupedPhaseCharge

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators Classical
local notation "Before" => SourceAudit.BeforeIn

/-- The exact mask mean at width scale, together with the integer
support charges from the grouped rounded cleaner. -/
noncomputable def halfSixGroupedEndpointRoundedCost {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (fixed : Fin r → Fin L) (group : Fin r → Fin c) : ℚ :=
  L*halfSixGroupedEndpointPhaseSum rows fixed group +
    (L*(((D-1)/4)*(univ.biUnion fun i => (rows i).toFinset).card) +
      ((L-1)/4)*(∑ i, if rows i = [] then 0 else L+(rows i).length-1) : ℕ)

theorem halfSixGroupedRoundedPhaseDebit_eq_endpoint_cost {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (positive : 0 < L) :
    (halfSixGroupedRoundedPhaseDebit rows D fixed group : ℚ) / Fintype.card (Fin c → Fin L) =
      halfSixGroupedEndpointRoundedCost rows D fixed group := by
  let N := Fintype.card (Fin c → Fin L)
  have nonempty : Nonempty (Fin c → Fin L) := ⟨fun _ => ⟨0,positive⟩⟩
  have nonzero : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold halfSixGroupedEndpointRoundedCost halfSixGroupedRoundedPhaseDebit
  rw [← halfSixGroupedPhaseMean_eq_endpoint_probabilities rows fixed group positive]
  unfold halfSixGroupedPhaseMean
  rw [Fintype.expect_eq_sum_div_card, ← Nat.cast_sum]
  push_cast
  field_simp [show (Fintype.card (Fin c → Fin L) : ℚ) ≠ 0 from nonzero]

/-- The exact sum of grouped endpoint probabilities can certify
rounded cleaning without enumerating translation profiles. -/
theorem regularization_list_output_average_half_six_of_grouped_endpoint_cost
    {n p r c L D retention : ℕ} (rows : Fin r → List (Fin n))
    (simple : ∀ i, (rows i).Nodup) (half : HalfBridgeFree (Before rows) 6)
    (positive : 0 < L) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (rowSupport : 3*(univ.filter fun i => rows i ≠ []).card ≤ p)
    (width : 3*(∑ i, (rows i).length) ≤ L*p)
    (degree : ∀ v, (occurrences (fun i => (rows i).toFinset) v).card ≤ D)
    (debit : let M := ∑ i, (rows i).length
      (L*M : ℕ)+(retention : ℚ)*halfSixGroupedEndpointRoundedCost rows D fixed group ≤
        ((retention*(L*M) : ℕ) : ℚ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ retention*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (rows i).length
  let N := Fintype.card (Fin c → Fin L)
  let B := halfSixGroupedRoundedPhaseDebit rows D fixed group
  have nonempty : Nonempty (Fin c → Fin L) := ⟨fun _ => ⟨0,positive⟩⟩
  have Npos : (0 : ℚ) < N := Nat.cast_pos.mpr Fintype.card_pos
  have debit' : ((L*M : ℕ) : ℚ)+(retention : ℚ)*((B : ℚ)/N) ≤
      ((retention*(L*M) : ℕ) : ℚ) := by
    rw [halfSixGroupedRoundedPhaseDebit_eq_endpoint_cost rows D fixed group positive]
    exact debit
  have fits : N*(L*M)+retention*B ≤ retention*(N*(L*M)) := by
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    have scaled := mul_le_mul_of_nonneg_right debit' Npos.le
    push_cast at scaled
    simp only [add_mul,mul_assoc,div_mul_cancel₀ _ (ne_of_gt Npos)] at scaled
    convert scaled using 1 <;> ring
  exact regularization_list_output_average_half_six_of_grouped_rounded_charge
    rows simple half positive fixed group rowSupport width degree fits

/-- Evaluating the rounded cost from ranks uses the same support
fees as evaluating the mask over all grouped translations. -/
theorem halfSixGroupedEndpointRoundedCost_eq_rank_endpoint_sum {n r c L : ℕ}
    (rows : Fin r → List (Fin n)) (D : ℕ) (fixed : Fin r → Fin L) (group : Fin r → Fin c)
    (positive : 0 < L) :
    halfSixGroupedEndpointRoundedCost rows D fixed group =
      L*halfSixGroupedRankEndpointSum rows fixed group +
        (L*(((D-1)/4)*(univ.biUnion fun i => (rows i).toFinset).card) +
          ((L-1)/4)*(∑ i, if rows i = [] then 0 else L+(rows i).length-1) : ℕ) := by
  unfold halfSixGroupedEndpointRoundedCost
  rw [← halfSixGroupedPhaseMean_eq_endpoint_probabilities rows fixed group positive,
    halfSixGroupedPhaseMean_eq_rank_endpoint_sum rows fixed group positive]

end OnlineReachabilityPreservers
