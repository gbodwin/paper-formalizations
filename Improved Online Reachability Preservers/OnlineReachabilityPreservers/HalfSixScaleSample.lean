import OnlineReachabilityPreservers.HalfSixScaleChoice

/-! A logarithmic cost in the inverse retained fraction for short pieces. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The cap times the number of slots is controlled even for widths
far above the original mean. Trim the slots to the original budget
before choosing a dyadic class. -/
theorem halfSix_sample_at_width {J : Type*} [Fintype J] [LinearOrder J] {n p W M r : ℕ}
    (pieces : J → List (Fin n)) (nd : ∀ j, (pieces j).Nodup)
    (free : HalfBridgeFree (Before pieces) 6)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (wide : M/p ≤ W) (room : Fintype.card J * W ≤ 6*M)
    (cap : ∀ j, (pieces j).length ≤ W)
    (mass : M ≤ r * ∑ j, (pieces j).length) (upper : (∑ j, (pieces j).length) ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (768000*(r*12*(2*(Nat.log 2 (144*r)+1))))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have pos := (Nat.div_pos long hp).trans_le wide
  have count : 1*(univ : Finset J).card ≤ 12*p := by
    rw [one_mul,card_univ]
    apply Nat.le_of_mul_le_mul_right _ pos
    have := Nat.mod_add_div M p
    have := Nat.mod_lt M hp
    have := Nat.mul_le_mul_left p wide
    have := Nat.le_mul_of_pos_right p pos
    rw [mul_assoc]
    omega
  obtain ⟨S,_,fit,high⟩ := trim_weights_ratio univ (fun j => (pieces j).length)
    (by decide : 1 ≤ 12) count
  let e := S.orderEmbOfFin rfl
  let rows := pieces ∘ e
  let A := ∑ i, (rows i).length
  have eq : (∑ j ∈ S, (pieces j).length) = A := by
    conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl,sum_map]
    rfl
  rw [one_mul,eq] at high
  have lower : M ≤ r*12*A := by
    rw [mul_assoc]
    exact mass.trans (Nat.mul_le_mul_left _ high)
  have positive : 0 < A := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at lower; omega
  have sq : 0 < S.card := by
    by_contra! h
    rw [← eq,card_eq_zero.mp (by omega : S.card = 0),sum_empty] at positive
    omega
  have bound : 2*S.card*W/A ≤ 144*r := by
    apply Nat.div_le_of_le_mul
    have total := (Nat.mul_le_mul_right W (card_le_univ S)).trans room
    calc
      _ = 2*(S.card*W) := by ring
      _ ≤ 2*(6*(r*12*A)) := Nat.mul_le_mul_left _ (total.trans (Nat.mul_le_mul_left _ lower))
      _ = _ := by ring
  obtain ⟨kept,sub,retained,small⟩ :=
    exists_capped_row_scale rows (fun i => cap (e i)) positive
  have allowed : HalfBridgeFree (Before kept) 6 := by
    intro k hk b early
    exact free hk (b.mapPaths e e.injective (fun i _ _ step =>
      listBefore_of_sublist (paths := rows) (nd _) (sub i) step)) (e.strictMono early)
  have credit : M ≤ (r*12*(2*(Nat.log 2 (144*r)+1)))*(∑ i, (kept i).length) := by
    rw [mul_assoc (r*12)]
    refine lower.trans (Nat.mul_le_mul_left _ (retained.trans (Nat.mul_le_mul_right _ ?_)))
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_mono_right bound))
  have ceiling : (∑ i, (kept i).length) ≤ M := by
    refine (sum_le_sum fun i _ => (sub i).length_le).trans ?_
    change A ≤ M
    rw [← eq]
    exact (sum_le_sum_of_subset (subset_univ S)).trans upper
  obtain ⟨v,hv,q,hq,clean,valid,ok,keep,ceil,caps⟩ :=
    regularization_list_output_average_half_six_of_row_mean kept
      (fun i => (sub i).nodup (nd _)) allowed hn sq dense (fit.trans long) credit ceiling small
  exact ⟨v,hv,q,hq.trans fit,clean,valid,ok,keep,ceil,caps⟩

end OnlineReachabilityPreservers
