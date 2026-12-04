import DirectedFlowCutGap.BinaryFractionalRows
import DirectedFlowCutGap.BinaryFractionalWalkBounds

namespace DirectedFlowCutGap.BinaryLightPriceUpdate

open scoped NNRat
open BinaryRational (Fraction StoredBounded decode one)
open BinaryFractionalRows (stored_raw_bound)

def multiplier (weight rate step : Fraction) : Fraction × ℕ :=
  let scaled := BinaryRational.mul weight rate
  let ratio := BinaryRational.div step scaled.1
  let increment := BinaryRational.add one ratio.1
  (increment.1, scaled.2 + ratio.2 + increment.2 + 4)

theorem multiplier_value (weight rate step : Fraction) :
    (decode (multiplier weight rate step).1).value =
      1 + (decode step).value / ((decode weight).value * (decode rate).value) := by
  simp only [multiplier, BinaryRational.add_decode, BinaryRational.div_decode, BinaryRational.mul_decode,
    RawNonnegativeRational.Code.value_add, RawNonnegativeRational.Code.value_div,
    RawNonnegativeRational.Code.value_mul, BinaryRational.decode_one, RawNonnegativeRational.Code.value_one]

theorem multiplier_bounds (weight rate step : Fraction) {width : ℕ}
    (w : StoredBounded weight width) (r : StoredBounded rate width)
    (s : StoredBounded step width) :
    StoredBounded (multiplier weight rate step).1 (3*width+5) ∧
      (multiplier weight rate step).2 ≤
        2048 * (width+1)^2 + 2048 * (2*width+2)^2 + 2048 * (3*width+3)^2 + 4 := by
  let scaled := BinaryRational.mul weight rate
  let ratio := BinaryRational.div step scaled.1
  have scaledFit : StoredBounded scaled.1 (2*width+1) := by
    simpa only [scaled, two_mul] using BinaryRational.mul_stored_bounded (stored_raw_bound w) (stored_raw_bound r)
  have ratioFit : StoredBounded ratio.1 (3*width+2) := by
    have raw := BinaryRational.div_stored_bounded (stored_raw_bound s) (stored_raw_bound scaledFit)
    change StoredBounded ratio.1 _ at raw
    rwa [show width+(2*width+1)+1 = 3*width+2 by omega] at raw
  have oneFit : StoredBounded one 1 := ⟨le_rfl, le_rfl⟩
  have sumFit := BinaryRational.add_stored_bounded (stored_raw_bound oneFit) (stored_raw_bound ratioFit)
  rw [show 1+(3*width+2)+2 = 3*width+5 by omega] at sumFit
  refine ⟨sumFit, ?_⟩
  have scaledPaid : scaled.2 ≤ 2048 * (width+1)^2 := BinaryRational.mul_charge w r
  have ratioPaid : ratio.2 ≤ 2048 * (2*width+1+1)^2 :=
    BinaryRational.div_charge (BinaryFractionalWalkBounds.stored_mono s (by omega)) scaledFit
  have sumPaid := BinaryRational.add_charge
    (BinaryFractionalWalkBounds.stored_mono oneFit (show 1 ≤ 3*width+2 by omega)) ratioFit
  rw [show 2*width+1+1 = 2*width+2 by omega] at ratioPaid
  rw [show 3*width+2+1 = 3*width+3 by omega] at sumPaid
  change scaled.2 + ratio.2 + (BinaryRational.add one ratio.1).2 + 4 ≤ _
  omega

def update (price factor : Fraction) (chosen : Bool) : Fraction × ℕ :=
  if chosen then
    let adjusted := BinaryRational.mul price factor
    (adjusted.1, adjusted.2 + 2)
  else (price, 2)

theorem update_value (price factor : Fraction) (chosen : Bool) :
    (decode (update price factor chosen).1).value =
      (decode price).value * (if chosen then (decode factor).value else 1) := by
  cases chosen <;> simp [update, BinaryRational.mul_decode, RawNonnegativeRational.Code.value_mul]

theorem update_bounds (price factor : Fraction) (chosen : Bool) {priceWidth factorWidth : ℕ}
    (p : StoredBounded price priceWidth) (f : StoredBounded factor factorWidth) :
    StoredBounded (update price factor chosen).1 (priceWidth+factorWidth+1) ∧
      (update price factor chosen).2 ≤ 2048 * (max priceWidth factorWidth+1)^2 + 2 := by
  cases chosen
  · exact ⟨BinaryFractionalWalkBounds.stored_mono p (by omega), by simp [update]⟩
  · have fee := BinaryRational.mul_charge
      (BinaryFractionalWalkBounds.stored_mono p (le_max_left _ _))
      (BinaryFractionalWalkBounds.stored_mono f (le_max_right _ _))
    exact ⟨BinaryRational.mul_stored_bounded (stored_raw_bound p) (stored_raw_bound f),
      Nat.add_le_add_right fee 2⟩

end DirectedFlowCutGap.BinaryLightPriceUpdate
