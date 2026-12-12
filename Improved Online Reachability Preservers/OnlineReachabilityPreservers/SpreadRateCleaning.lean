import OnlineReachabilityPreservers.SpreadRateBounds
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning

/-! Rate-sensitive output averages at every cutoff from four onwards. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.RateCleaning
open Finset
variable {n p k t : ℕ} {half : Bool} {P : Powers} {K : ℝ}

noncomputable def loss (K : ℝ) (t : ℕ) := max ⌈16*K⌉₊ (spreadLoss (t^2))

noncomputable def scale (K : ℝ) (P : Powers) (n p M : ℕ) :=
  ⌈8*K*P.cross n p / M⌉₊ + 1

theorem Bound.clean (bound : Bound half n p P K) (hk : 1 ≤ K) (four : 4 ≤ k)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (ok : localOrderAdmissible half k rows) (positive : 0 < ∑ i, (rows i).length)
    (pos : 0<t) (fit : 8*K*P.cross n p ≤ (t:ℝ)*∑ i, ((rows i).length:ℝ)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ loss K t*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  change 0<M at positive
  have nonneg : 0 ≤ K := by linarith
  by_cases large : 8*K*((n:ℝ)+p) ≤ ∑ i, ((rows i).length:ℝ)
  · obtain ⟨v,hv,q,hq,out,nd,legal,keep,cap,caps⟩ := regularization_of_spread ss ok positive
      (bound.spread nonneg four rows ss ok pos large fit)
    exact ⟨v,hv,q,hq,out,nd,legal,keep.trans (Nat.mul_le_mul_right _
      (le_max_right ..)),cap,caps⟩
  have realBound : (M:ℝ) ≤ (loss K t:ℝ)*(max n p:ℕ) := calc
    _ ≤ 8*K*((n:ℝ)+p) := by simpa only [M,Nat.cast_sum] using (le_of_not_ge large)
    _ ≤ 8*K*(2*(max n p:ℕ)) := mul_le_mul_of_nonneg_left
      (by exact_mod_cast (show n+p ≤ 2*max n p by omega)) (by positivity)
    _ = 16*K*(max n p:ℕ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.le_ceil (16*K)).trans
      (Nat.cast_le.mpr (le_max_left ..))) (by positivity)
  have small : M ≤ loss K t*max n p := by exact_mod_cast realBound
  have pc : 0 < loss K t := lt_of_lt_of_le (by unfold spreadLoss; positivity) (le_max_right ..)
  have room : M ≤ loss K t*max (min n M) (min p M) := by
    rw [← min_max_distrib_right,mul_min]
    exact le_min small (Nat.le_mul_of_pos_left _ pc)
  have present : (pieceIncidences rows univ).Nonempty :=
    card_pos.mp ((pieceIncidences_card ss univ).symm ▸ positive)
  obtain ⟨⟨i,x⟩,_⟩ := present
  obtain ⟨v,hv,q,hq,out,nd,legal,keep,cap,caps⟩ :=
    regularization_list_output_average_of_linear_mass_with_factor (k := k) half
      (lt_min (Nat.zero_lt_of_lt x.isLt) positive) (lt_min (Nat.zero_lt_of_lt i.isLt) positive)
      (min_le_right ..) (min_le_right ..) room
  exact ⟨v,hv.trans (min_le_left ..),q,hq.trans (min_le_left ..),out,nd,legal,keep,cap,caps⟩

theorem Bound.indexed (bound : Bound half n p P K) (hk : 1 ≤ K) (four : 4 ≤ k)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (ok : localOrderAdmissible half k rows) (positive : 0 < ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ loss K (scale K P n p M)*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  refine bound.clean hk four rows ss ok positive (Nat.succ_pos _) ?_
  rw [← Nat.cast_sum]
  apply (div_le_iff₀ (Nat.cast_pos.mpr positive)).mp
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))

theorem Bound.literal (bound : Bound half n p P K) (hk : 1 ≤ K) (four : 4 ≤ k)
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i≠[] ∧ (rows i).Nodup) (ok : localOrderAdmissible half k rows)
    (hn : 0<n) (hp : 0<p) (dense : n ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧
      M ≤ (18*loss K (scale K P n p M))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  exact regularization_list_output_average_distinct_of_indexed_with_retention rows distinct
    (fun i => (valid i).1) (fun i => (valid i).2) ok (by omega) hn hp dense
    (fun _ => bound.indexed hk four rows (fun i => (valid i).2) ok (hn.trans_le dense))

end OnlineReachabilityPreservers.RateCleaning
