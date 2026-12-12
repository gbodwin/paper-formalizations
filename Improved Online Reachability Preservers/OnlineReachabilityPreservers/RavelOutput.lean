import OnlineReachabilityPreservers.RavelSample

/-! Output averages from a global allowance for the distinct landing keys. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p r : ℕ}

def Ravel.Certificate (rows : Fin p → List (Fin n)) (r : ℕ) : Prop :=
  let M := ∑ i, (rows i).length
  ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
    (∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y) ∧
    (∀ P z B, ¬ SharedDeparture kept P z B) ∧
    M + (univ.filter fun i => rows i ≠ []).card ≤ 10 * (∑ i, (kept i).length) ∧
    200 * Ravel.charge kept (M/p) ≤ r*M

theorem regularization_list_output_average_half_six_of_landing_keys
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (hr : 0 < r) (cert : Ravel.Certificate rows r) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (10000000000000*r)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  have scale := Nat.le_mul_of_pos_right 10000000000000 hr
  by_cases wide : 100 ≤ M/p
  · obtain ⟨kept,sub,unique,safe,credit,few⟩ := cert
    let K := ∑ i, (kept i).length
    let L := M/p
    let C := ∑ i, (compatibleRowEndpoints kept i L).card
    have nd (i) := (sub i).nodup (ss i)
    have ok : HalfBridgeFree (Before kept) 6 :=
      localOrderAdmissible_of_sublist (half := true) ss sub free
    by_cases big : K ≤ 2*C
    · obtain ⟨v,hv,q,hq,out,simple,valid,mass,cap,caps⟩ :=
        regularization_list_output_average_half_six_of_compatible_endpoints rows ss free hn hp dense long
          (by decide : 0 < 2) ⟨kept,sub,unique,safe,credit,big⟩
      exact ⟨v,hv,q,hq,out,simple,valid,mass.trans (Nat.mul_le_mul_right _ (by omega)),cap,caps⟩
    have many : M ≤ 20 * ∑ i, (Ravel.rest kept L i).card := by
      have eq : (∑ i, (Ravel.rest kept L i).card) + C = K := by
        unfold C K
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        exact (card_sdiff_add_card_eq_card (show compatibleRowEndpoints kept i L ⊆
          (kept i).toFinset from filter_subset ..)).trans (List.toFinset_card_of_nodup (nd i))
      have lower : M ≤ 10*K := (Nat.le_add_right ..).trans credit
      omega
    obtain ⟨v,hv,q,hq,out,simple,valid,mass,cap,caps⟩ := Ravel.sample nd ok unique safe hn hp
      dense long (sum_le_sum fun i _ => (sub i).length_le) wide many hr few
    exact ⟨v,hv,q,hq,out,simple,valid,mass.trans (Nat.mul_le_mul_right _ (by omega)),cap,caps⟩
  have bound := Nat.lt_mul_of_div_lt (show M/p < 100 by omega) hp
  exact regularization_list_output_average_of_linear_mass_with_factor (k := 6) true hn hp dense long
    (bound.le.trans (Nat.mul_le_mul (by omega) (le_max_right ..)))

end OnlineReachabilityPreservers
