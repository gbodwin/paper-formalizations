import OnlineReachabilityPreservers.FactorTwoFrozenFullThree
import OnlineReachabilityPreservers.FlexibleWengerBudgetCells

/-! Cutoff-three comparison when the path budget is at most eight times the vertex budget. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A shifted cubic estimate caps the half mass by four times a given
scale when the two budgets and the additive loss fit that scale. -/
theorem half_three_mass_le_four_of_asymmetric_volume {n p scale cutoff : ℕ}
    (hn : 0 < n) (hp : 0 < p) (volume : (n*p)^2 ≤ 9*scale^3)
    (charge : 64*(64*n+p) ≤ scale)
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (half : HalfBridgeFree (SourceAudit.BeforeIn paths) cutoff) (three : 3 ≤ cutoff) :
    (∑ i, (paths i).length) ≤ 4*scale := by
  let M := ∑ i, (paths i).length
  let S := M-M/64-(64*n+p)
  have cube : S^3 ≤ 6*(n*p)^2 :=
    half_three_latest_intersection_shifted_mass_cube_le hn hp paths simple half three 63
  by_contra! excess
  change 4*scale < M at excess
  have floor : 64*(M/64) ≤ M := Nat.mul_div_le _ _
  have gap : 251*scale < 64*S := by dsimp only [S]; omega
  have cap : (64*S)^3 ≤ (251*scale)^3 := calc
    _ = 64^3*S^3 := by ring
    _ ≤ 64^3*(6*(n*p)^2) := Nat.mul_le_mul_left _ cube
    _ ≤ 64^3*(6*(9*scale^3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ volume)
    _ = (64^3*6*9)*scale^3 := by ring
    _ ≤ 251^3*scale^3 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring
  exact (not_lt_of_ge cap) (pow_lt_pow_left₀ gap (Nat.zero_le _) (by decide : 3 ≠ 0))

private theorem wenger_asymmetric_unsaturated_volume {n p q height : ℕ}
    (positive : 0 < n*p) (volume : q^6 ≤ 8*(n*p))
    (cap : 64*(n*p) ≤ 65*(height*q^2)) :
    (n*p)^2 ≤ 9*height^3 := by
  apply Nat.le_of_mul_le_mul_right (c := n*p) _ positive
  apply Nat.le_of_mul_le_mul_left (c := 64^3) _ (by decide)
  calc
    _ = (64*(n*p))^3 := by ring
    _ ≤ (65*(height*q^2))^3 := Nat.pow_le_pow_left cap _
    _ = (65^3*height^3)*q^6 := by ring
    _ ≤ (65^3*height^3)*(8*(n*p)) := Nat.mul_le_mul_left _ volume
    _ = (8*65^3)*(height^3*(n*p)) := by ring
    _ ≤ (9*64^3)*(height^3*(n*p)) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

/-- The two load scales of the asymmetric Wenger witness control the
cubic estimate even when one axis is saturated. -/
theorem wenger_asymmetric_volume {n p q width degree : ℕ}
    (positive : 0 < n*p) (ordered : n ≤ p) (ratio : p ≤ 8*n)
    (volume : q^6 ≤ 8*(n*p)) (nBound : n ≤ 4*q^3) (pBound : p ≤ 8*q^3)
    (widthFit : 64*n ≤ 65*(width*q^2) ∨ 64*q ≤ 65*width)
    (degreeFit : 64*p ≤ 65*(degree*q^2) ∨ degree = 2*q) :
    (n*p)^2 ≤ 9*(min (n*degree) (p*width))^3 := by
  have byDegree : (n*p)^2 ≤ 9*(n*degree)^3 := by
    rcases degreeFit with unsaturated | rfl
    · exact wenger_asymmetric_unsaturated_volume positive volume (by
        convert Nat.mul_le_mul_left n unsaturated using 1 <;> ring)
    · have pSquare : p^2 ≤ 64*n*q^3 := calc
        _ = p*p := by ring
        _ ≤ (8*n)*(8*q^3) := Nat.mul_le_mul ratio pBound
        _ = _ := by ring
      calc
        _ = n^2*p^2 := by ring
        _ ≤ n^2*(64*n*q^3) := Nat.mul_le_mul_left _ pSquare
        _ = 8*(n*(2*q))^3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have byWidth : (n*p)^2 ≤ 9*(p*width)^3 := by
    rcases widthFit with unsaturated | saturated
    · exact wenger_asymmetric_unsaturated_volume positive volume (by
        convert Nat.mul_le_mul_left p unsaturated using 1 <;> ring)
    · have nSquare : n^2 ≤ (4*p)*q^3 := calc
        _ = n*n := by ring
        _ ≤ p*(4*q^3) := Nat.mul_le_mul ordered nBound
        _ = _ := by ring
      apply Nat.le_of_mul_le_mul_left (c := 64^3) _ (by decide)
      calc
        _ = (64^3*p^2)*n^2 := by ring
        _ ≤ (64^3*p^2)*((4*p)*q^3) := Nat.mul_le_mul_left _ nSquare
        _ = (4*p^3)*(64*q)^3 := by ring
        _ ≤ (4*p^3)*(65*width)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left saturated 3)
        _ = (4*65^3)*(p*width)^3 := by ring
        _ ≤ (9*64^3)*(p*width)^3 := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
  rcases le_total (n*degree) (p*width) with left | right
  · rwa [min_eq_left left]
  · rwa [min_eq_right right]

/-- For path-heavy budgets, switch scales when the vertex budget needs
another layer. The larger slope set remains available for the paths. -/
theorem exists_path_heavy_wenger_scale {n p : ℕ}
    (large : 65536^3 ≤ n) (ordered : n ≤ p) (ratio : p ≤ 8*n) :
    ∃ m : ℕ, 0 < m ∧ let q := 2^m
      65536 ≤ q ∧ q^3 ≤ 8*n ∧ 32*n ≤ 127*q^3 ∧ p ≤ 8*q^3 ∧ q^6 ≤ 8*(n*p) := by
  let m := Nat.log 8 p
  let q := 2^m
  have pLarge : 65536^3 ≤ p := large.trans ordered
  have pPos : 0 < p := (show 0 < 65536^3 by decide).trans_le pLarge
  have size : 16 ≤ m := Nat.le_log_of_pow_le (by decide) pLarge
  have qLarge : 65536 ≤ q := Nat.pow_le_pow_right (by decide : 0 < 2) size
  have cube : q^3 = 8^m := by dsimp only [q]; rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have lower : q^3 ≤ p := cube.trans_le (Nat.pow_log_le_self 8 pPos.ne')
  have upper : p < 8*q^3 := calc
    _ < 8^(m+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 8) p
    _ = _ := by rw [cube,pow_succ,Nat.mul_comm]
  by_cases small : 32*n ≤ 127*q^3
  · refine ⟨m,by omega,qLarge,lower.trans ratio,small,upper.le,?_⟩
    calc
      _ = q^3*q^3 := by ring
      _ ≤ (8*n)*p := Nat.mul_le_mul (lower.trans ratio) lower
      _ = _ := by ring
  · let r := 2*q
    have field : 2^(m+1) = r := by simp [r,q,pow_succ,Nat.mul_comm]
    have rLarge : 65536 ≤ r := qLarge.trans (Nat.le_mul_of_pos_left _ (by decide))
    have rCube : r^3 = 8*q^3 := by dsimp only [r]; ring
    have rSixth : r^6 ≤ 8*(n*p) := by
      have scale : 7*q^3 ≤ 2*n := by omega
      have product : (7*q^3)^2 ≤ (2*n)*(2*p) := by
        rw [pow_two]
        exact Nat.mul_le_mul scale (scale.trans (Nat.mul_le_mul_left 2 ordered))
      apply Nat.le_of_mul_le_mul_left (c := 49) _ (by decide)
      calc
        _ = 64*(7*q^3)^2 := by dsimp only [r]; ring
        _ ≤ 64*((2*n)*(2*p)) := Nat.mul_le_mul_left _ product
        _ = 256*(n*p) := by ring
        _ ≤ (49*8)*(n*p) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring
    refine ⟨m+1,by omega,?_⟩
    dsimp only
    rw [field]
    refine ⟨rLarge, ?_, ?_, ?_, rSixth⟩ <;> rw [rCube] <;> omega

/-- Select the two widths with a spare vertex layer for padding the
literal half benchmark. -/
theorem exists_path_heavy_wenger_widths {n p q : ℕ} (large : 65536 ≤ q)
    (nLower : q^3 ≤ 8*n) (nUpper : 32*n ≤ 127*q^3) (pUpper : p ≤ 8*q^3)
    (ordered : n ≤ p) (ratio : p ≤ 8*n) :
    ∃ width degree : ℕ,
      4160 ≤ width ∧ 4608 ≤ degree ∧ width ≤ q ∧ degree ≤ 2*q ∧
      (width+1)*q^2 ≤ n ∧ n ≤ 4*(width*q^2) ∧
      degree*q^2 ≤ p ∧ p ≤ 4*(degree*q^2) ∧
      (64*n ≤ 65*(width*q^2) ∨ 64*q ≤ 65*width) ∧
      (64*p ≤ 65*(degree*q^2) ∨ degree = 2*q) ∧
      64*(64*n+p) ≤ min (n*degree) (p*width) := by
  let available := min q (n/q^2)
  let width := available-1
  let degree := min (2*q) (p/q^2)
  have qPos : 0 < q := by omega
  have squarePos : 0 < q^2 := pow_pos qPos 2
  have floorLower : 4609 ≤ n/q^2 := by
    apply (Nat.le_div_iff_mul_le squarePos).mpr
    have scale : 8*(4609*q^2) ≤ q^3 := calc
      _ = (8*4609)*q^2 := by ring
      _ ≤ q*q^2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    omega
  have availLarge : 4609 ≤ available := le_min (by omega) floorLower
  have widthLarge : 4608 ≤ width := by dsimp only [width]; omega
  have addBack : width+1 = available := Nat.sub_add_cancel (by omega)
  have degreeLarge : 4608 ≤ degree :=
    le_min (by omega) (by
      have := Nat.div_le_div_right (c := q^2) ordered
      omega)
  have widthBound : width ≤ q := (Nat.sub_le _ _).trans (min_le_left _ _)
  have spare : (width+1)*q^2 ≤ n := by
    rw [addBack]
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have degreeBudget : degree*q^2 ≤ p :=
    (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have widthCover : n ≤ 4*(width*q^2) := by
    by_cases saturated : q ≤ n/q^2
    · have full : width+1 = q := addBack.trans (min_eq_left saturated)
      have factor : 127*q^3 ≤ 128*(width*q^2) := calc
        _ = (127*q)*q^2 := by ring
        _ ≤ (128*width)*q^2 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
      omega
    · have quotient : width+1 = n/q^2 := addBack.trans (min_eq_right (by omega))
      have next : n < (width+2)*q^2 := by
        rw [show width+2 = n/q^2+1 by omega,Nat.mul_comm]
        exact Nat.lt_mul_div_succ n squarePos
      exact next.le.trans ((Nat.mul_le_mul_right (q^2) (show width+2 ≤ 4*width by omega)).trans_eq (by ring))
  have widthScale : 64*n ≤ 65*(width*q^2) ∨ 64*q ≤ 65*width := by
    by_cases saturated : q ≤ n/q^2
    · have full : width+1 = q := addBack.trans (min_eq_left saturated)
      exact Or.inr (by omega)
    · have quotient : width+1 = n/q^2 := addBack.trans (min_eq_right (by omega))
      have next : n < (width+2)*q^2 := by
        rw [show width+2 = n/q^2+1 by omega,Nat.mul_comm]
        exact Nat.lt_mul_div_succ n squarePos
      left
      calc
        _ ≤ 64*((width+2)*q^2) := Nat.mul_le_mul_left _ next.le
        _ = (64*(width+2))*q^2 := by ring
        _ ≤ (65*width)*q^2 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
  have degreeData : p ≤ 4*(degree*q^2) ∧ (64*p ≤ 65*(degree*q^2) ∨ degree = 2*q) := by
    by_cases saturated : 2*q ≤ p/q^2
    · have full : degree = 2*q := min_eq_left saturated
      refine ⟨pUpper.trans_eq ?_, Or.inr full⟩
      rw [full]
      ring
    · have quotient : degree = p/q^2 := min_eq_right (by omega)
      have next : p < (degree+1)*q^2 := by
        rw [quotient,Nat.mul_comm]
        exact Nat.lt_mul_div_succ p squarePos
      refine ⟨next.le.trans ((Nat.mul_le_mul_right (q^2) (show degree+1 ≤ 4*degree by omega)).trans_eq (by ring)),?_⟩
      left
      calc
        _ ≤ 64*((degree+1)*q^2) := Nat.mul_le_mul_left _ next.le
        _ = (64*(degree+1))*q^2 := by ring
        _ ≤ (65*degree)*q^2 := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
  refine ⟨width,degree,by omega,degreeLarge,widthBound,min_le_left _ _,spare,widthCover,
    degreeBudget,degreeData.1,widthScale,degreeData.2,le_min ?_ ?_⟩
  · exact (show 64*(64*n+p) ≤ n*4608 by omega).trans (Nat.mul_le_mul_left _ degreeLarge)
  · exact (show 64*(64*n+p) ≤ p*4160 by omega).trans (Nat.mul_le_mul_left _ (by omega))

/-- Path budgets up to eight times the vertex budget admit the literal
cutoff-three comparison with the original-average caps. -/
theorem localOrderDistinctExtremal_frozen_full_three_at_path_heavy_budget_ratio_eight {n p : ℕ}
    (large : 65536^3 ≤ n) (ordered : n ≤ p) (ratio : p ≤ 8*n) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v),
        Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 16*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  have hn : 0 < n := (show 0 < 65536^3 by decide).trans_le large
  have hp : 0 < p := hn.trans_le ordered
  obtain ⟨m, mPos, qLarge, nLower, nUpper, pUpper, volume⟩ :=
    exists_path_heavy_wenger_scale large ordered ratio
  let q := 2^m
  obtain ⟨width, degree, widthLarge, degreeLarge, widthFit, degreeFit, spare, nCover, pFit, pCover,
      widthScale, degreeScale, charge⟩ :=
    exists_path_heavy_wenger_widths qLarge nLower nUpper pUpper ordered ratio
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  let K := GaloisField 2 m
  let _ : Fintype K := Fintype.ofFinite K
  have card : Fintype.card K = q :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m mPos.ne')
  have seed := wenger_full_three_rows_at_total_degree K (length := width) (total := degree)
    (by omega) (by omega) (card.symm ▸ widthFit) (card.symm ▸ degreeFit)
  dsimp only at seed
  rw [card] at seed
  obtain ⟨rows, distinct, valid, full, mass, degrees⟩ := seed
  have nonempty (i) : rows i ≠ [] ∧ (rows i).Nodup :=
    ⟨List.length_pos_iff.mp (by rw [(valid i).2]; omega), (valid i).1⟩
  have layerSpare : width*q^2+q^2 ≤ n := by simpa only [Nat.add_mul, Nat.one_mul] using spare
  have nFit : width*q^2 ≤ n := (Nat.le_add_right _ _).trans layerSpare
  obtain ⟨candidate, candidateDistinct, candidateValid, candidateFull, candidateMass⟩ :=
    literal_full_three_with_spare_layer (by omega : 16 ≤ q) layerSpare pFit pUpper rows distinct nonempty full
  obtain ⟨paths, unique, simple, half, maximal, _, _⟩ :=
    localOrderDistinctExtremal_isDense (k := 3) true hp
      ⟨candidate, candidateDistinct, candidateValid, candidateFull.halfFree⟩
  let M := ∑ i, (paths i).length
  have lower : (∑ i, (rows i).length) ≤ M :=
    candidateMass.trans (maximal candidate candidateDistinct candidateValid candidateFull.halfFree)
  have nBound : n ≤ 4*q^3 := by change 32*n ≤ 127*q^3 at nUpper; omega
  have volumeBound := wenger_asymmetric_volume (Nat.mul_pos hn hp) ordered ratio volume nBound pUpper
    widthScale degreeScale
  have upper : M ≤ 4*min (n*degree) (p*width) :=
    half_three_mass_le_four_of_asymmetric_volume hn hp volumeBound charge paths (fun i => (simple i).2)
      half le_rfl
  have lowV : M ≤ 4*(n*degree) := upper.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
  have lowP : M ≤ 4*(p*width) := upper.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  have highV : n*degree ≤ 4*M := calc
    _ ≤ (4*(width*q^2))*degree := Nat.mul_le_mul_right _ nCover
    _ = 4*(∑ i, (rows i).length) := by rw [mass]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ lower
  have highP : p*width ≤ 4*M := calc
    _ ≤ (4*(degree*q^2))*width := Nat.mul_le_mul_right _ pCover
    _ = 4*(∑ i, (rows i).length) := by rw [mass]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ lower
  have capsAt {budget load : ℕ} (positive : 0 < budget) (lo : M ≤ 4*(budget*load))
      (hi : budget*load ≤ 4*M) :
      (M:ℝ)/(4*(budget:ℝ)) ≤ load ∧ (load:ℝ) ≤ 4*(M:ℝ)/budget := by
    have pos : (0:ℝ) < budget := Nat.cast_pos.mpr positive
    have loR : (M:ℝ) ≤ 4*((budget:ℝ)*load) := by exact_mod_cast lo
    have hiR : (budget:ℝ)*load ≤ 4*(M:ℝ) := by exact_mod_cast hi
    refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, (le_div_iff₀ pos).mpr ?_⟩
    · convert loR using 1
      ring
    · simpa only [mul_comm (load:ℝ)] using hiR
  have caps : frozenListCaps n p M rows := by
    simp only [frozenListCaps, degrees, fun i => (valid i).2]
    exact ⟨fun _ => capsAt hn lowV highV, fun _ => capsAt hp lowP highP⟩
  have retain : M ≤ 16*(∑ i, (rows i).length) := calc
    _ ≤ 4*(n*degree) := lowV
    _ ≤ 4*((4*(width*q^2))*degree) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ nCover)
    _ = _ := by rw [mass]; ring
  exact ⟨paths, unique, simple, half, maximal, _, nFit, _, pFit, rows, distinct,
    nonempty, full, lower, retain, caps⟩

end OnlineReachabilityPreservers
