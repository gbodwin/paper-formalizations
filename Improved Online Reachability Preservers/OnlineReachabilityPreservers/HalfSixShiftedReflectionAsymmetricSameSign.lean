import OnlineReachabilityPreservers.HalfSixShiftedReflectionAsymmetricBandExchange
import OnlineReachabilityPreservers.HalfSixShiftedReflectionReversedBlocks

namespace OnlineReachabilityPreservers

open Finset
open scoped BigOperators

/-- Removing each block's starting rank and adding it to that row's
origin preserves the exact asymmetric tail threshold. -/
theorem signedComparisonTailWidth_eq_of_block_bases {L : ℕ}
    (positive : 0 < L) (o p : Fin L) (s t : Bool) (baseI baseJ a b c d : ℕ) :
    let o' : Fin L := ⟨(baseI + o.val) % L, Nat.mod_lt _ positive⟩
    let p' : Fin L := ⟨(baseJ + p.val) % L, Nat.mod_lt _ positive⟩
    signedComparisonTailWidth o p s t (baseI+a) (baseI+b) (baseJ+c) (baseJ+d) =
      signedComparisonTailWidth o' p' s t a b c d := by
  simp only [signedComparisonTailWidth, signedComparisonPositiveRanks_start_mod_of_base positive]

/-- With equal signs, equal gaps and an unsaturated pair of widths,
only the normalized displacement branch affects band eligibility. -/
theorem halfSixOppositeCaseFitsAsymmetricBand_iff_sameSign {n r L : ℕ}
    (rows : Fin r → List (Fin n)) (o : Fin r → Fin L) (s : Fin r → Bool)
    (h t : Fin r → ℕ) (i j : Fin r) (x y : Fin n)
    (small : h i+t i<L) (same : s i=s j)
    (gap : (rows i).idxOf y-(rows i).idxOf x = (rows j).idxOf x-(rows j).idxOf y) :
    halfSixOppositeCaseFitsAsymmetricBand rows o s h t (i,j,x,y) ↔
    asymmetricThresholdFits L (h i) (t i)
      (signedComparisonTailWidth (o i) (o j) (s i) (s j)
        ((rows i).idxOf x) ((rows i).idxOf y) ((rows j).idxOf y) ((rows j).idxOf x)) := by
  simp only [halfSixOppositeCaseFitsAsymmetricBand, halfSixOppositeCaseFitsAsymmetricReflection,
    Nat.not_le_of_gt small, gap, same, ne_eq, not_true_eq_false, false_and, true_and, or_false, false_or,
    asymmetricThresholdFits]

private def lengthSixteenSameSignRanks (flip : Bool) (a b : Fin 16) : ℕ × ℕ × ℕ × ℕ :=
  if flip then (15-b.val,15-a.val,a.val,b.val) else (a.val,b.val,15-b.val,15-a.val)

def lengthSixteenSameSignCaseWidth (o p : Fin 10) (sign flip : Bool) (a b : Fin 16) : ℕ :=
  let (i₁,i₂,j₁,j₂) := lengthSixteenSameSignRanks flip a b
  signedComparisonTailWidth o p sign sign i₁ i₂ j₁ j₂

def lengthSixteenSameSignCaseCharge (o p : Fin 10) (sign flip : Bool) (a b : Fin 16) : ℕ :=
  let (i₁,i₂,j₁,j₂) := lengthSixteenSameSignRanks flip a b
  let first := signedComparisonPositiveRanks o sign i₁ i₂
  let other := signedComparisonPositiveRanks p sign j₁ j₂
  commonPhaseCrossingOnlyCount 10 first.1 first.2 other.1 other.2

/-- Normalized phase sum outside a head and tail band for one direction of
a shared length-sixteen block with equal signs. Both starting ranks
have been absorbed into the origins. -/
def lengthSixteenSameSignExceptional (o p : Fin 10) (sign flip : Bool)
    (head tail : ℕ) : ℕ :=
  ∑ a : Fin 16, ∑ b : Fin 16, if a < b then
    if asymmetricThresholdFits 10 head tail (lengthSixteenSameSignCaseWidth o p sign flip a b)
      then 0 else lengthSixteenSameSignCaseCharge o p sign flip a b
  else 0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem lengthSixteenSameSignExceptional_of_four (o : Fin 10) :
    ∀ (p : Fin 10) (sign flip : Bool) (head : Fin 5),
      80 ≤ lengthSixteenSameSignExceptional o p sign flip head.val (4-head.val) := by
  fin_cases o <;> decide +kernel

/-- With a total head and tail width at most four, every equal-sign
direction leaves at least eighty units of exceptional comparison debit. -/
theorem lengthSixteenSameSignExceptional_lower (o p : Fin 10) (sign flip : Bool)
    (head tail : ℕ) (short : head + tail ≤ 4) :
    80 ≤ lengthSixteenSameSignExceptional o p sign flip head tail := by
  have alternative := lengthSixteenSameSignExceptional_of_four o p sign flip ⟨head, by omega⟩
  refine alternative.trans ?_
  unfold lengthSixteenSameSignExceptional
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  by_cases ordered : a < b
  · simp only [ordered, ite_true]
    let width := lengthSixteenSameSignCaseWidth o p sign flip a b
    change (if asymmetricThresholdFits 10 head (4-head) width then 0 else _) ≤
      (if asymmetricThresholdFits 10 head tail width then 0 else _)
    by_cases fits : asymmetricThresholdFits 10 head tail width
    · have grown : asymmetricThresholdFits 10 head (4-head) width :=
        fits.imp (fun t => t.trans (by omega)) id
      simp only [fits, grown, ite_true, le_refl]
    · rw [ite_eq_right fits]
      split
      · exact Nat.zero_le _
      · exact le_rfl
  · simp [ordered]

end OnlineReachabilityPreservers
