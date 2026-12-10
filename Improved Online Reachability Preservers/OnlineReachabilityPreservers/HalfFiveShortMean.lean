import OnlineReachabilityPreservers.ActiveRemainderTrim
import OnlineReachabilityPreservers.HalfFiveFittedRowRepair
import OnlineReachabilityPreservers.FrozenRoundedWidthTrimming

/-! Short original mean row length allows half-five cleaning with both original budgets. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn

private theorem half_five_short_mean_row_limit {h u y a endMass goal : ℝ}
    (fits : h ≤ 1) (upper : u ≤ 1) (split : y + a = u)
    (positive : 0 < h) (endLower : 1 / 2 ≤ endMass) (endUpper : endMass ≤ 1)
    (first : goal ≤ 12 / 23) (middle : goal ≤ (1 / 2 + endMass) / 2)
    (final : goal ≤ endMass - endMass ^ 2 / 8)
    (repair : if 2 * h ≤ 1 then 12 ≤ 23 * u else 1 + (2 * endMass - 1) * h ≤ 2 * u)
    (paid : 8 * h * a ≤ (max 0 (u - 2 * (1 - h))) ^ 2) : goal ≤ y := by
  by_cases few : 2 * h ≤ 1
  · rw [ite_eq_left few] at repair
    rw [max_eq_left (by linarith : u - 2 * (1 - h) ≤ 0)] at paid
    have noLoss : a ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < 8 * h)
      simpa using paid
    linarith
  rw [ite_eq_right few] at repair
  let k := 1 / 2 + (endMass - 1 / 2) * h
  let uPaid := max 0 (u - 2 * (1 - h))
  let kPaid := max 0 (k - 2 * (1 - h))
  let fraction := 2 * h - 1
  have large : 1 < 2 * h := not_le.mp few
  have fractionNonnegative : 0 ≤ fraction := by dsimp [fraction]; linarith
  have fractionFit : fraction ≤ h := by dsimp [fraction]; linarith
  have kBound : k ≤ u := by dsimp [k]; linarith
  have endNonneg : 0 ≤ endMass := by linarith
  have uPaidNonneg : 0 ≤ uPaid := le_max_left _ _
  have kPaidNonneg : 0 ≤ kPaid := le_max_left _ _
  have uPaidBound : uPaid ≤ 1 := max_le (by norm_num) (by linarith)
  have kPaidBound : kPaid ≤ uPaid := max_le_max_left _ (by linarith)
  have diff : uPaid - kPaid ≤ u - k := by
    by_cases on : 0 ≤ u - 2 * (1 - h)
    · dsimp only [uPaid]; rw [max_eq_right on]
      have base : k - 2 * (1 - h) ≤ kPaid := le_max_right _ _
      linarith
    · dsimp only [uPaid]; rw [max_eq_left (le_of_not_ge on)]
      linarith
  have diffCharge : uPaid ^ 2 - kPaid ^ 2 ≤ 8 * h * (u - k) := by
    have one := mul_le_mul_of_nonneg_right diff (add_nonneg uPaidNonneg kPaidNonneg)
    have two := mul_le_mul_of_nonneg_left
      (show uPaid + kPaid ≤ 8 * h by linarith) (sub_nonneg.mpr kBound)
    nlinarith only [one, two]
  have optimalK : kPaid ≤ fraction * endMass := by
    apply max_le (by positivity)
    have gap := mul_nonneg (sub_nonneg.mpr fits) (show 0 ≤ 3 / 2 - endMass by linarith)
    dsimp [k, fraction]
    nlinarith only [gap]
  have sq := mul_self_le_mul_self kPaidNonneg optimalK
  have sqFraction := mul_le_mul_of_nonneg_right fractionFit fractionNonnegative
  have scaled := mul_le_mul_of_nonneg_right sqFraction (sq_nonneg endMass)
  have loss : kPaid ^ 2 ≤ h * fraction * endMass ^ 2 := by nlinarith only [sq, scaled]
  have startWeighted := mul_le_mul_of_nonneg_left middle (show 0 ≤ 1 - fraction by linarith)
  have finishWeighted := mul_le_mul_of_nonneg_left final fractionNonnegative
  have blend : k = (1 - fraction) * ((1 / 2 + endMass) / 2) + fraction * endMass := by
    dsimp [k, fraction]; ring
  have margin : goal ≤ k - fraction * endMass ^ 2 / 8 := by
    linarith only [startWeighted, finishWeighted, blend]
  have marginWeighted := mul_le_mul_of_nonneg_left margin (show 0 ≤ 8 * h by positivity)
  have sumPaid : 8 * h * u = 8 * h * y + 8 * h * a := by rw [← split]; ring
  change 8 * h * a ≤ uPaid ^ 2 at paid
  have obtained : 8 * h * a ≤ h * fraction * endMass ^ 2 + 8 * h * (u - k) := by
    linarith only [paid, diffCharge, loss]
  have result : 8 * h * goal ≤ 8 * h * y := calc
    _ ≤ 8 * h * (k - fraction * endMass ^ 2 / 8) := marginWeighted
    _ = 8 * h * u - (h * fraction * endMass ^ 2 + 8 * h * (u - k)) := by ring
    _ ≤ 8 * h * u - 8 * h * a := sub_le_sub_left obtained _
    _ = 8 * h * y := by rw [sumPaid]; ring
  exact le_of_mul_le_mul_left result (by positivity)


/-- The sharp active-remainder trim leaves enough mass for degree fitting
at short original mean widths, without bounding the opposite overlaps. -/
private theorem half_five_short_mean_row_fit {p M T K R loss cap : ℕ}
    (positive : 0 < M) (hp : 0 < p) (live : T ≤ p) (active : 0 < T)
    (upper : K ≤ M) (split : R + loss = K)
    (repair : if 2 * T ≤ p then 12 * M ≤ 23 * K else M + T ≤ 2 * K)
    (capacity : 2 * M ≤ cap * p)
    (paid : 4 * cap * T * loss ≤ (K - (p - T) * cap)^2) :
    (M ≤ 12 * p → 63 * M ≤ 125 * R) ∧
    (2 * M ≤ 17 * p → 14 * M ≤ 27 * R) ∧ (2 * M ≤ 27 * p → M ≤ 2 * R) := by
  have mp : 0 < (M : ℝ) := Nat.cast_pos.mpr positive
  have pp : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
  have hFit : (T : ℝ) / p ≤ 1 := (div_le_one pp).mpr (by exact_mod_cast live)
  have hPositive : 0 < (T : ℝ) / p := div_pos (Nat.cast_pos.mpr active) pp
  have uFit : (K : ℝ) / M ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast upper)
  have sum : (R : ℝ) / M + (loss : ℝ) / M = (K : ℝ) / M := by
    rw [← add_div]
    congr 1
    exact_mod_cast split
  have small : 2 * ((T : ℝ) / p) ≤ 1 ↔ 2 * T ≤ p := by
    rw [← mul_div_assoc, div_le_iff₀ pp, one_mul]
    exact_mod_cast (Iff.rfl : 2 * (T : ℝ) ≤ p ↔ _)
  have hRepair {e : ℝ} (lower : 2 * e - 1 ≤ (p : ℝ) / M) :
      if 2 * ((T : ℝ) / p) ≤ 1 then 12 ≤ 23 * ((K : ℝ) / M)
      else 1 + (2 * e - 1) * ((T : ℝ) / p) ≤ 2 * ((K : ℝ) / M) := by
    by_cases few : 2 * T ≤ p
    · rw [ite_eq_left few] at repair
      rw [ite_eq_left (small.mpr few), ← mul_div_assoc]
      exact (le_div_iff₀ mp).mpr (by exact_mod_cast repair)
    · rw [ite_eq_right few] at repair
      rw [ite_eq_right (fun h => few (small.mp h))]
      have bound : (M : ℝ) + T ≤ 2 * (K : ℝ) := by exact_mod_cast repair
      have normalized := (div_le_div_iff_of_pos_right mp).mpr bound
      have identity : 1 + ((p : ℝ) / M) * ((T : ℝ) / p) = ((M : ℝ) + T) / M := by
        field_simp [mp.ne', pp.ne']
      have comparison := mul_le_mul_of_nonneg_right lower hPositive.le
      calc
        _ ≤ 1 + ((p : ℝ) / M) * ((T : ℝ) / p) := by simpa only [add_comm] using add_le_add_left comparison 1
        _ = ((M : ℝ) + T) / M := identity
        _ ≤ (2 : ℝ) * K / M := normalized
        _ = _ := by rw [mul_div_assoc]
  have slackScaled : 2 * M * (p - T) ≤ p * ((p - T) * cap) := calc
    _ ≤ (cap * p) * (p - T) := Nat.mul_le_mul_right _ capacity
    _ = _ := by ring
  have partScaled : p * (K - (p - T) * cap) ≤ p * K - 2 * M * (p - T) := by
    rw [Nat.mul_sub_left_distrib]
    exact Nat.sub_le_sub_left slackScaled _
  have charge : 8 * M * p * T * loss ≤ (p * K - 2 * M * (p - T))^2 := calc
    _ = (4 * (2 * M)) * p * T * loss := by ring
    _ ≤ (4 * (cap * p)) * p * T * loss :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ capacity)))
    _ = p^2 * (4 * cap * T * loss) := by ring
    _ ≤ p^2 * (K - (p - T) * cap)^2 := Nat.mul_le_mul_left _ paid
    _ = (p * (K - (p - T) * cap))^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left partScaled 2
  have truncated : ((p * K - 2 * M * (p - T) : ℕ) : ℝ) =
      max 0 ((p : ℝ) * K - 2 * M * ((p : ℝ) - T)) := by
    have rewriteCost : ((2 * M * (p - T) : ℕ) : ℝ) = 2 * M * ((p : ℝ) - T) := by
      rw [Nat.cast_mul, Nat.cast_sub live]
      push_cast
      rfl
    by_cases on : 2 * M * (p - T) ≤ p * K
    · rw [Nat.cast_sub on, rewriteCost, Nat.cast_mul, max_eq_right]
      have nonnegative : ((2 * M * (p - T) : ℕ) : ℝ) ≤ ((p * K : ℕ) : ℝ) := by exact_mod_cast on
      rw [rewriteCost, Nat.cast_mul] at nonnegative
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge on), Nat.cast_zero, max_eq_left]
      have nonpositive : ((p * K : ℕ) : ℝ) ≤ ((2 * M * (p - T) : ℕ) : ℝ) := by
        exact_mod_cast (le_of_not_ge on)
      rw [rewriteCost, Nat.cast_mul] at nonpositive
      linarith
  have recast : ((p * K - 2 * M * (p - T) : ℕ) : ℝ) =
      ((p : ℝ) * M) * max 0 ((K : ℝ) / M - 2 * (1 - (T : ℝ) / p)) := by
    have expansion : ((p : ℝ) * M) * ((K : ℝ) / M - 2 * (1 - (T : ℝ) / p)) =
        (p : ℝ) * K - 2 * M * ((p : ℝ) - T) := by field_simp [mp.ne', pp.ne']
    rw [truncated, ← expansion, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  have hPaid : 8 * ((T : ℝ) / p) * ((loss : ℝ) / M) ≤
      (max 0 ((K : ℝ) / M - 2 * (1 - (T : ℝ) / p)))^2 := by
    have bound : (8 : ℝ) * M * p * T * loss ≤ ((p * K - 2 * M * (p - T) : ℕ) : ℝ)^2 := by
      exact_mod_cast charge
    rw [recast] at bound
    have normalized := (div_le_div_iff_of_pos_right (by positivity : 0 < ((p : ℝ) * M)^2)).mpr bound
    convert normalized using 1 <;> field_simp [mp.ne', pp.ne']
  have localBound {e goal : ℝ} (lo : 1/2 ≤ e) (hi : e ≤ 1)
      (first : goal ≤ 12/23) (middle : goal ≤ (1/2 + e)/2) (last : goal ≤ e-e^2/8)
      (lower : 2 * e - 1 ≤ (p : ℝ) / M) : goal ≤ (R : ℝ) / M :=
    half_five_short_mean_row_limit hFit uFit sum hPositive lo hi first middle last (hRepair lower) hPaid
  constructor
  · intro mean
    have lower : 2 * (13 / 24 : ℝ) - 1 ≤ (p : ℝ) / M := by
      have meanReal : (M : ℝ) ≤ 12 * (p : ℝ) := by exact_mod_cast mean
      exact (le_div_iff₀ mp).mpr (by linarith)
    have enough := (le_div_iff₀ mp).mp (localBound (e := 13/24) (goal := 63/125)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lower)
    exact_mod_cast (show (63 : ℝ) * M ≤ 125 * (R : ℝ) by linarith)
  · refine ⟨?_, ?_⟩
    · intro width
      have lower : 2 * (19 / 34 : ℝ) - 1 ≤ (p : ℝ) / M := by
        have meanReal : (2 : ℝ) * M ≤ 17 * (p : ℝ) := by exact_mod_cast width
        exact (le_div_iff₀ mp).mpr (by linarith)
      have enough := (le_div_iff₀ mp).mp (localBound (e := 19/34) (goal := 14/27)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lower)
      exact_mod_cast (show (14 : ℝ) * M ≤ 27 * (R : ℝ) by linarith)
    · intro width
      have lower : 2 * (29 / 54 : ℝ) - 1 ≤ (p : ℝ) / M := by
        have meanReal : (2 : ℝ) * M ≤ 27 * (p : ℝ) := by exact_mod_cast width
        exact (le_div_iff₀ mp).mpr (by linarith)
      have enough := (le_div_iff₀ mp).mp (localBound (e := 29/54) (goal := 1/2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lower)
      exact_mod_cast (show (M : ℝ) ≤ 2 * (R : ℝ) by linarith)

/-- In the second short-width range, the rounded path lower cap saves
enough additional mass to pay the quadratic degree trim. -/
private theorem half_five_short_mean_rounded_degree_fit {n p M K R loss : ℕ}
    (positive : 0 < M) (hp : 0 < p)
    (meanLower : 17 * p ≤ 2 * M) (meanUpper : M ≤ 12 * p)
    (lower : 63 * M ≤ 125 * K) (upper : K ≤ M) (split : R + loss = K)
    (paid : 15 * M * loss ≤ K ^ 2) :
    M + 2000 * frozenLowerPeelCharge n p M ≤ 2000 * R := by
  have mp : 0 < (M : ℝ) := Nat.cast_pos.mpr positive
  have ulo : (63 : ℝ) * M ≤ 125 * (K : ℝ) := by exact_mod_cast lower
  have uhi : (K : ℝ) ≤ M := by exact_mod_cast upper
  have pay : (15 : ℝ) * M * loss ≤ (K : ℝ)^2 := by exact_mod_cast paid
  have part : (R : ℝ) + loss = K := by exact_mod_cast split
  have comp := mul_nonneg (sub_nonneg.mpr ulo)
    (show 0 ≤ 1812 * (M : ℝ) - 125 * (K : ℝ) by linarith)
  have decomposition : (15 : ℝ) * M * K = 15 * M * R + 15 * M * loss := by rw [← part]; ring
  have result : (15 * (M : ℝ)) * ((487 / 1000 : ℝ) * M) ≤ (15 * (M : ℝ)) * R := by
    nlinarith only [comp, pay, decomposition, sq_nonneg (M : ℝ)]
  have kept := le_of_mul_le_mul_left result (show 0 < 15 * (M : ℝ) by positivity)
  have keptNat : 487 * M ≤ 1000 * R := by
    exact_mod_cast (show (487 : ℝ) * M ≤ 1000 * (R : ℝ) by linarith)
  let d := (M - 1) / (4 * n)
  let l := (M - 1) / (4 * p)
  have dCap : 4 * (n * d) ≤ M := calc
    _ = d * (4 * n) := by ring
    _ ≤ M - 1 := Nat.div_mul_le_self _ _
    _ ≤ M := Nat.sub_le _ _
  have lCap : l ≤ 2 := by
    apply Nat.lt_succ_iff.mp
    exact (Nat.div_lt_iff_lt_mul (show 0 < 4 * p by omega)).mpr (by omega)
  have pCap := Nat.mul_le_mul_left p lCap
  have lCharge := Nat.mul_le_mul_left 17 pCap
  have step : 17 * (p * 2) = 2 * (17 * p) := by ring
  rw [step] at lCharge
  have total : 68 * frozenLowerPeelCharge n p M ≤ 33 * M := by
    change 68 * (n * d + p * l) ≤ _
    rw [Nat.mul_add]
    omega
  omega

private theorem exists_half_five_active_aligned_pieces {n p T M : ℕ}
    (rows : Fin T → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (unique : UniqueOppositePartnersAtVertices rows)
    (hp : 0 < p) (long : p ≤ M) (live : T ≤ p) (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ q ≤ p, ∃ fitted : Fin q → List (Fin n), ∃ loss cap : ℕ,
      (∀ i, (fitted i).Nodup) ∧ HalfBridgeFree (Before fitted) 5 ∧
      UniqueOppositePartnersAtVertices fitted ∧ (∀ i, (fitted i).length ≤ 4 * M / p) ∧
      (∑ i, (fitted i).length) + loss = ∑ i, (rows i).length ∧ 2 * M ≤ cap * p ∧
      4 * cap * T * loss ≤ ((∑ i, (rows i).length) - (p - T) * cap)^2 := by
  classical
  let L := 4 * M / p
  let threshold := L / 2 + 1
  have Lpos : 0 < L := (four_average_width hp long).1
  obtain ⟨sizes, pieces, pieceSimple, pieceFree, pieceUnique, width, mass, _, remainder⟩ :=
    split_of_local_opposite_partners_with_profile_and_degrees rows simple free unique Lpos
  let J := Σₗ i : Fin T, Fin (sizes i)
  let full : Finset J := univ.filter fun i => L / 2 < (pieces i).length
  have rest : (univ \ full).card ≤ T := by
    have same : univ \ full = univ.filter (fun i => (pieces i).length ≤ L / 2) := by
      ext i
      simp [full]
    rwa [same]
  have capacity : 2 * M ≤ threshold * p := half_average_width_capacity hp
  have pieceUpper : (∑ i : J, (pieces i).length) ≤ M := mass.trans_le upper
  obtain ⟨kept, fits, lossBound, _⟩ :=
    trim_full_weight_blocks_quadratic_of_active_remainders (fun i : J => (pieces i).length)
      full (show 0 < threshold by omega) live
      (fun i on => Nat.succ_le_of_lt (mem_filter.mp on).2)
      rest (pieceUpper.trans (show M ≤ threshold * p by omega))
  let q := kept.card
  let order : Fin q ≃o kept := Fintype.orderIsoFinOfCardEq _ (Fintype.card_coe _)
  let selected (i : Fin q) := pieces (order i).val
  have massSelected :
      (∑ i, (selected i).length) + (∑ i ∈ univ \ kept, (pieces i).length) =
        ∑ i : J, (pieces i).length := by
    change (∑ i, (pieces (order.toEquiv i).val).length) + (∑ i ∈ univ \ kept, (pieces i).length) = _
    rw [Equiv.sum_comp order.toEquiv (fun i : kept => (pieces i.val).length)]
    rw [← Finset.sum_subtype kept (fun _ => Iff.rfl) (fun i => (pieces i).length)]
    exact (add_comm _ _).trans (sum_sdiff (subset_univ kept))
  have selectedFree : HalfBridgeFree (Before selected) 5 := by
    intro k limit b earlier
    exact pieceFree limit (b.mapPaths (fun i => (order i).val)
      (Subtype.val_injective.comp order.injective) (fun _ _ _ h => h)) (order.strictMono earlier)
  have selectedUnique : UniqueOppositePartnersAtVertices selected := by
    intro x i j k first second
    exact order.injective (Subtype.ext (pieceUnique first second))
  rw [mass] at massSelected lossBound
  exact ⟨q, fits, selected, _, threshold, fun i => pieceSimple (order i).val, selectedFree,
    selectedUnique, fun i => width (order i).val, massSelected, capacity, lossBound⟩



private theorem half_five_moderate_mean_rounded_degree_fit {n p M K R loss : ℕ}
    (positive : 0 < M) (fee : 6000 * frozenLowerPeelCharge n p M ≤ 2897 * M)
    (lower : M ≤ 2 * K) (upper : K ≤ M) (split : R + loss = K)
    (paid : 15 * M * loss ≤ K^2) :
    M + 2000 * frozenLowerPeelCharge n p M ≤ 2000 * R := by
  have mp : 0 < (M : ℝ) := Nat.cast_pos.mpr positive
  have ulo : (M : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast lower
  have uhi : (K : ℝ) ≤ M := by exact_mod_cast upper
  have pay : (15 : ℝ) * M * loss ≤ (K : ℝ)^2 := by exact_mod_cast paid
  have part : (R : ℝ) + loss = K := by exact_mod_cast split
  have comp := mul_nonneg (sub_nonneg.mpr ulo) (show 0 ≤ 29 * (M : ℝ) - 2 * (K : ℝ) by linarith)
  have decomposition : (15 : ℝ) * M * K = 15 * M * R + 15 * M * loss := by rw [← part]; ring
  have result : (15 * (M : ℝ)) * ((29 / 60 : ℝ) * M) ≤ (15 * (M : ℝ)) * R := by
    nlinarith only [comp, pay, decomposition]
  have kept := le_of_mul_le_mul_left result (show 0 < 15 * (M : ℝ) by positivity)
  have keptNat : 29 * M ≤ 60 * R := by exact_mod_cast (show (29 : ℝ) * M ≤ 60 * (R : ℝ) by linarith)
  omega

private theorem regularization_list_frozen_half_five_of_short_mean_or_rounded_charge {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (mean : 2 * (∑ i, (rows i).length) ≤ 27 * p)
    (charge : let M := ∑ i, (rows i).length
      M ≤ 12 * p ∨ 6000 * frozenLowerPeelCharge n p M ≤ 2897 * M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  classical
  let M := ∑ i, (rows i).length
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨v, vFit, q, qFit, clean, simple, allowed, retained, upper, caps⟩ :=
      regularization_list_frozen_low_mass rows simple free (by decide) hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, simple, fun _ ok bridge _ => (allowed ok).false bridge,
      by omega, upper, caps⟩
  have nRoom : 8 * n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans (le_of_lt (not_le.mp low))
  let positiveRows := (univ : Finset (Fin p)).filter fun i => rows i ≠ []
  let T := positiveRows.card
  have tFit : T ≤ p := by simpa only [Fintype.card_fin] using card_le_univ positiveRows
  have tPos : 0 < T := by
    by_contra nonpos
    have empty (i : Fin p) : rows i = [] := by
      by_contra nonempty
      exact nonpos (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, nonempty⟩⟩)
    have zeroMass : M = 0 := by simp [M, empty]
    omega
  have countActive : T = ∑ i : Fin p, if rows i = [] then 0 else 1 := by
    change (univ.filter fun i => rows i ≠ []).card = _
    rw [card_filter]
    apply sum_congr rfl
    intro i _
    by_cases empty : rows i = [] <;> simp [empty]
  have three : HalfBridgeFree (Before rows) 3 := fun _ h => free (h.trans (by decide))
  have repair : ∃ kept : Fin p → List (Fin n), (∀ i, (kept i).Sublist (rows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧
      (if 2 * T ≤ p then 12 * M ≤ 23 * (∑ i, (kept i).length)
        else M + T ≤ 2 * (∑ i, (kept i).length)) := by
    by_cases few : 2 * T ≤ p
    · simpa only [ite_eq_left few] using exists_twelve_twenty_thirds_partner_repair rows simple three
    · simpa only [ite_eq_right few, ← countActive] using
        exists_half_mass_partner_repair_with_nonempty_credit rows simple three
  obtain ⟨kept, sub, unique, retained⟩ := repair
  let order : Fin T ≃o positiveRows := Fintype.orderIsoFinOfCardEq _ (Fintype.card_coe _)
  let original (i : Fin T) := (order i).val
  have originalInjective : Function.Injective original := Subtype.val_injective.comp order.injective
  let live (i : Fin T) := kept (original i)
  have keptFree := localOrderAdmissible_of_sublist (half := true) simple sub free
  have liveSimple (i : Fin T) : (live i).Nodup := (sub (original i)).nodup (simple (original i))
  have liveFree : HalfBridgeFree (Before live) 5 := by
    intro k limit b earlier
    exact keptFree limit (b.mapPaths original originalInjective (fun _ _ _ h => h))
      (order.strictMono earlier)
  have liveUnique : UniqueOppositePartnersAtVertices live := by
    intro x i j k first second
    exact originalInjective (unique first second)
  have liveMass : (∑ i, (live i).length) = ∑ i, (kept i).length := by
    change (∑ i, (kept (order.toEquiv i).val).length) = _
    rw [Equiv.sum_comp order.toEquiv (fun i : positiveRows => (kept i.val).length)]
    apply (sum_attach positiveRows (fun i => (kept i).length)).trans
    apply sum_subset (subset_univ positiveRows)
    intro i _ outside
    have empty : rows i = [] := by
      by_contra nonempty
      exact outside (mem_filter.mpr ⟨mem_univ i, nonempty⟩)
    simpa [empty] using (sub i).length_le
  have upper : (∑ i, (live i).length) ≤ M := by
    rw [liveMass]
    exact sum_le_sum fun i _ => (sub i).length_le
  obtain ⟨q, qFit, fitted, loss, cap, fitSimple, fitFree, fitUnique, width, split, capFit, paid⟩ :=
    exists_half_five_active_aligned_pieces live liveSimple liveFree liveUnique hp long tFit upper
  rw [← liveMass] at retained
  obtain ⟨smallMargin, firstMargin, moderateMargin⟩ :=
    half_five_short_mean_row_fit (hn.trans_le dense) hp tFit tPos upper split retained capFit paid
  have finalUpper : (∑ i, (fitted i).length) ≤ M := by omega
  have fits : Fintype.card (Fin q) ≤ p := by simpa using qFit
  by_cases first : 2 * M ≤ 17 * p
  · exact regularization_list_frozen_half_five_of_packed_vertices_and_fitted_rows
      fitted fitSimple fitFree fitUnique hn hp nRoom long width fits (firstMargin first) finalUpper
  · refine regularization_list_frozen_half_five_of_packed_vertices_and_rounded_degree_margin
      fitted fitSimple fitFree fitUnique hn hp nRoom long width fits finalUpper ?_
    intro R vertexLoss vertexSplit vertexPaid
    have capacity := packed_degree_trim_capacity hn nRoom
    have denominator : 15 * M ≤ 4 * ((4 * M / n - 1) * n) := by omega
    have degreePaid := (Nat.mul_le_mul_right vertexLoss denominator).trans vertexPaid
    rcases charge with short | fee
    · exact half_five_short_mean_rounded_degree_fit (hn.trans_le dense) hp (by omega) short
        (smallMargin short) finalUpper vertexSplit degreePaid
    · exact half_five_moderate_mean_rounded_degree_fit (hn.trans_le dense) fee
        (moderateMargin mean) finalUpper vertexSplit degreePaid


/-- Half-five-free systems of short original mean row length admit the
original frozen caps even with arbitrary opposite overlaps and degrees. -/
theorem regularization_list_frozen_half_five_of_short_mean {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (mean : (∑ i, (rows i).length) ≤ 12 * p) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_list_frozen_half_five_of_short_mean_or_rounded_charge
    rows simple free hn hp dense long (by omega) (Or.inl mean)

/-- The original rounded charge allows a wider mean-length range. -/
theorem regularization_list_frozen_half_five_of_moderate_mean_and_charge {n p : ℕ}
    (rows : Fin p → List (Fin n)) (simple : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 5) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (rows i).length) (long : p ≤ ∑ i, (rows i).length)
    (mean : 2 * (∑ i, (rows i).length) ≤ 27 * p)
    (fee : let M := ∑ i, (rows i).length
      6000 * frozenLowerPeelCharge n p M ≤ 2897 * M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 5 ∧
      M ≤ 2000 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  exact regularization_list_frozen_half_five_of_short_mean_or_rounded_charge
    rows simple free hn hp dense long mean (Or.inr fee)

/-- Short-mean half-five cleaning for distinct nonempty input and output rows. -/
theorem regularization_literal_frozen_half_five_of_short_mean {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (mean : (∑ i, (rows i).length) ≤ 12 * p) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_short_mean rows (fun i => (valid i).2)
        free hn hp dense long mean)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

/-- Moderate-mean cleaning for distinct nonempty input and output rows. -/
theorem regularization_literal_frozen_half_five_of_moderate_mean_and_charge {n p : ℕ}
    (rows : Fin p → List (Fin n)) (distinct : Function.Injective rows)
    (valid : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (free : HalfBridgeFree (Before rows) 5)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (mean : 2 * (∑ i, (rows i).length) ≤ 27 * p)
    (fee : let M := ∑ i, (rows i).length
      6000 * frozenLowerPeelCharge n p M ≤ 2897 * M) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 5 ∧ M ≤ 2000 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  obtain ⟨v, vFit, q, qFit, clean, injective, live, simple, allowed, retain, upper, caps⟩ :=
    regularization_list_frozen_distinct_of_indexed (half := true) (retention := 2000) rows distinct
      (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense (by decide)
      (fun long => regularization_list_frozen_half_five_of_moderate_mean_and_charge rows (fun i => (valid i).2)
        free hn hp dense long mean fee)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨live i, simple i⟩, allowed, retain, upper, caps⟩

end OnlineReachabilityPreservers
