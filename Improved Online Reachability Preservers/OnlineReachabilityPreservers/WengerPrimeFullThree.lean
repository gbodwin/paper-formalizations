import OnlineReachabilityPreservers.WengerPrimeWidths
import OnlineReachabilityPreservers.WengerPrimeVolume

/-! A full-three witness with the original half-maximum caps, on a
continuous range of aspect ratios. The extra layer is used only to
compare with the literal maximum, never in the regular output. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- At sufficiently large product, retain at least one quarter of the
exact half-three mass at the starting averages whenever n ≤ 6p and p ≤ 24n. -/
theorem localOrderDistinctExtremal_frozen_full_three_at_prime_power_scale {n p : ℕ}
    (large : 65536^6 ≤ n*p) (vertices : n ≤ 6*p) (pathBudget : p ≤ 24*n) :
    ∃ paths : Fin p → List (Fin n), Function.Injective paths ∧
      (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧ HalfBridgeFree (Before paths) 3 ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → HalfBridgeFree (Before other) 3 →
        (∑ i, (other i).length) ≤ ∑ i, (paths i).length) ∧
      let M := ∑ i, (paths i).length
      ∃ v ≤ n, ∃ r ≤ p, ∃ rows : Fin r → List (Fin v),
        Function.Injective rows ∧ (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ BridgeFree (Before rows) 3 ∧
        (∑ i, (rows i).length) ≤ M ∧ M ≤ 4*(∑ i, (rows i).length) ∧
        frozenListCaps n p M rows := by
  have positive : 0 < n*p := (show 0 < 65536^6 by decide).trans_le large
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at positive)
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro h; simp [h] at positive)
  obtain ⟨r, e, prime, ext, h⟩ :=
    WengerPrime.exists_scale large vertices pathBudget
  let q := r^e
  change 93000 ≤ q ∧ 12*(n*p) ≤ 5*q^6 ∧ 4*q^6 ≤ 39*(n*p) ∧
    q^3 ≤ 16*n ∧ q^3 ≤ 8*p ∧ n ≤ 2*q^3 ∧ p ≤ 4*q^3 ∧
    2*n^2 ≤ 19*p*q^3 ∧ p^2 ≤ 76*n*q^3 at h
  obtain ⟨big, lo, hi, nSmall, pSmall, nLarge, pLarge, nSquare, pSquare⟩ := h
  obtain ⟨width, widthLarge, widthFit, spare, nCover, widthScale⟩ :=
    WengerPrime.layers (k := 512) (by decide) (by decide) (by omega) (le_refl q) nSmall
      (by rw [show q*q^2 = q^3 by ring]; exact nLarge)
  obtain ⟨degree, degreeLarge, degreeFit, spareRows, pCover, degreeScale⟩ :=
    WengerPrime.layers (k := 11264) (b := 2*q) (by decide) (by decide) (by omega) (by omega) pSmall
      (by rw [show 2*(2*q*q^2) = 4*q^3 by ring]; exact pLarge)
  have pFit : degree*q^2 ≤ p :=
    (Nat.mul_le_mul_right _ (Nat.le_succ degree)).trans spareRows
  have pUpper : p ≤ 8*q^3 := by omega
  let _ : Fact (Nat.Prime r) := ⟨prime⟩
  let K := GaloisField r e
  let _ : Fintype K := Fintype.ofFinite K
  have card : Fintype.card K = q :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card r e (by omega))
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
  have volume := WengerPrime.volume positive lo hi nSquare pSquare nFit pFit widthScale degreeScale
  have nLoad : n*degree ≤ 2*(width*degree*q^2) := calc
    _ ≤ 2*(width*q^2)*degree := Nat.mul_le_mul_right _ nCover
    _ = _ := by ring
  have pLoad : p*width ≤ 2*(width*degree*q^2) := calc
    _ ≤ 2*(degree*q^2)*width := Nat.mul_le_mul_right _ pCover
    _ = _ := by ring
  have charge : 64*(64*n+p) ≤ width*degree*q^2 := by
    have d := Nat.mul_le_mul_left n degreeLarge
    omega
  have upper : M ≤ 4*(width*degree*q^2) :=
    WengerPrime.half_mass hn hp volume charge paths (fun i => (simple i).2) half
  have retain : M ≤ 4*(∑ i, (rows i).length) := by rwa [mass]
  have lowV : M ≤ 4*(n*degree) := upper.trans (Nat.mul_le_mul_left _ (by
    convert Nat.mul_le_mul_right degree nFit using 1
    ring))
  have lowP : M ≤ 4*(p*width) := upper.trans (Nat.mul_le_mul_left _ (by
    convert Nat.mul_le_mul_right width pFit using 1
    ring))
  have witness : width*degree*q^2 ≤ M := mass.symm.trans_le lower
  have highV : n*degree ≤ 4*M := by omega
  have highP : p*width ≤ 4*M := by omega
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
  exact ⟨paths, unique, simple, half, maximal, _, nFit, _, pFit, rows, distinct,
    nonempty, full, lower, retain, caps⟩

end OnlineReachabilityPreservers
