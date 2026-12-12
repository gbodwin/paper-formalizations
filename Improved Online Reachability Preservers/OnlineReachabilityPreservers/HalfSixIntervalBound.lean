import OnlineReachabilityPreservers.HalfSixIntervalOnly

/-! Use the row split before degree regularization. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.IncidenceSample
open Finset
local notation "Before" => SourceAudit.BeforeIn

theorem interval_output {n p M r : ℕ} (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6)
    (one : LinearRows rows) (safe : FullThreeReturnIntervalsAvoidDirectedTriangles rows)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (low : M ≤ r*∑ i, (rows i).length) (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (768000*(4*r))*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      listOutputAverageCaps clean := by
  by_cases large : 2*p ≤ ∑ i, (rows i).length
  · obtain ⟨out,nd,ok,len,keep,cap⟩ := interval_uniform ss free one safe hp large
    refine regularization_list_output_average_half_six_of_row_mean out nd ok hn hp dense long
      (low.trans ((Nat.mul_le_mul_left r keep).trans (by ring_nf; exact le_rfl))) (cap.trans upper) ?_
    intro i
    have count : (univ.filter fun j => out j ≠ []).card ≤ p := by
      simpa using card_le_univ (univ.filter fun j => out j ≠ [])
    simp only [len,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ count).trans (by omega)
  apply regularization_list_output_average_of_linear_mass_with_factor (k := 6) true hn hp dense long
  have h : (∑ i, (rows i).length) ≤ 2*max n p := by omega
  exact low.trans ((Nat.mul_le_mul_left r h).trans (by ring_nf; omega))

end OnlineReachabilityPreservers.IncidenceSample
