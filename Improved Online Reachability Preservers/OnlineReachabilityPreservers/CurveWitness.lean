import OnlineReachabilityPreservers.CurvePadding

/-! Apply a rectangular field construction to the original-average
comparison, reserving a layer to certify feasibility at exact budgets. -/

set_option autoImplicit false

namespace OnlineReachabilityPreservers.Curve

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- A common interface for the quadratic and Hermitian families in
either orientation, including a choice of reversed paths. -/
def Supply (A B S : ℕ) : Prop :=
  ∀ w d : ℕ, 2 ≤ w → 3 ≤ d → w ≤ A → d ≤ 2*B →
    ∃ rows : Fin (d*S) → List (Fin (w*S)), Function.Injective rows ∧
      (∀ i, (rows i).Nodup ∧ (rows i).length = w) ∧ BridgeFree (Before rows) 3 ∧
      (∑ i, (rows i).length) = w*d*S ∧
      ∀ v, (occurrences (fun i => (rows i).toFinset) v).card = d

theorem witness {n p A B S : ℕ}
    (positive : 0 < n*p) (product : A*B = S) (a : 500000 ≤ A) (b : 500000 ≤ B)
    (lo : n*p ≤ 4*S^3) (hi : 4*S^3 ≤ 39*(n*p))
    (nCap : n ≤ 3*(A*S)) (pCap : p ≤ 3*(B*S))
    (nSquare : n^2 ≤ 8*p*A^3) (pSquare : p^2 ≤ 8*n*B^3)
    (supply : Supply A B S) : Quarter n p := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at positive)
  have hp : 0 < p := Nat.pos_of_ne_zero (by intro h; simp [h] at positive)
  obtain ⟨width, widthLarge, widthFit, spare, nCover, widthScale⟩ :=
    layers product a (by omega) le_rfl hi nCap pCap
  obtain ⟨degree, degreeLarge, degreeFit, spareRows, pCover, degreeScale⟩ :=
    layers (C := 2*B) ((Nat.mul_comm B A).trans product) b (by omega) (by omega)
      (by rw [Nat.mul_comm p n]; exact hi) pCap nCap
  have pFit : degree*S ≤ p := (Nat.mul_le_mul_right _ (Nat.le_succ degree)).trans spareRows
  have pUpper : 4*p ≤ S^2 := calc
    _ ≤ 4*(3*(B*S)) := Nat.mul_le_mul_left _ pCap
    _ = (12*B)*S := by ring
    _ ≤ (A*B)*S := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by rw [product, pow_two]
  have seed := supply width degree (by omega) (by omega) widthFit degreeFit
  obtain ⟨rows, distinct, valid, full, mass, degrees⟩ := seed
  have nonempty (i) : rows i ≠ [] ∧ (rows i).Nodup :=
    ⟨List.length_pos_iff.mp (by rw [(valid i).2]; omega), (valid i).1⟩
  have layerSpare : width*S+S ≤ n := by simpa only [Nat.add_mul, Nat.one_mul] using spare
  have nFit : width*S ≤ n := (Nat.le_add_right _ _).trans layerSpare
  obtain ⟨candidate, candidateDistinct, candidateValid, candidateFull, candidateMass⟩ :=
    pad layerSpare pFit pUpper rows distinct nonempty full
  obtain ⟨paths, unique, simple, half, maximal, _, _⟩ :=
    localOrderDistinctExtremal_isDense (k := 3) true hp
      ⟨candidate, candidateDistinct, candidateValid, candidateFull.halfFree⟩
  let M := ∑ i, (paths i).length
  have lower : (∑ i, (rows i).length) ≤ M :=
    candidateMass.trans (maximal candidate candidateDistinct candidateValid candidateFull.halfFree)
  have volume := Curve.volume positive product lo hi nSquare pSquare widthScale degreeScale
  have nLoad : n*degree ≤ 3*(width*degree*S) := calc
    _ ≤ 3*(width*S)*degree := Nat.mul_le_mul_right _ nCover
    _ = _ := by ring
  have pLoad : p*width ≤ 3*(width*degree*S) := calc
    _ ≤ 3*(degree*S)*width := Nat.mul_le_mul_right _ pCover
    _ = _ := by ring
  have charge : 64*(64*n+p) ≤ width*degree*S := by
    have d := Nat.mul_le_mul_left n degreeLarge
    have w := Nat.mul_le_mul_left p widthLarge
    omega
  have upper : M ≤ 4*(width*degree*S) :=
    WengerPrime.half_mass hn hp volume charge paths (fun i => (simple i).2) half
  have retain : M ≤ 4*(∑ i, (rows i).length) := by rwa [mass]
  have lowV : M ≤ 4*(n*degree) := upper.trans (Nat.mul_le_mul_left _ (by
    convert Nat.mul_le_mul_right degree nFit using 1
    ring))
  have lowP : M ≤ 4*(p*width) := upper.trans (Nat.mul_le_mul_left _ (by
    convert Nat.mul_le_mul_right width pFit using 1
    ring))
  have witness : width*degree*S ≤ M := mass.symm.trans_le lower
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

end OnlineReachabilityPreservers.Curve
