import DirectedFlowCutGap.DistancePotentialCover
import DirectedFlowCutGap.MeasuredGroupedBandFamily

/-! Run the measured grouped construction on the original graph-only wire.
The recorded charge composes the parser and cached distance tables with
signature grouping, clipped minima, the shift schedule, and cut emission. -/
namespace DirectedFlowCutGap.MeasuredGroupedFamilyWire

open scoped NNRat
open BinaryArithmetic (Bits value value_lt)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryNaturalView (encode encode_value encode_bits encode_paid decode_value)
open MeasuredDistanceCoordinates (Entry prepare)
open DistancePotentialCover.Grouped (FamilyOutput familyOnSource)

private theorem preparedFacts {source : Bits} {n : Nat} {A : Adjacency n}
    {period : Nat} {entries : Vector (Vector Entry n) n}
    (found : (prepare source).1 = some ⟨n,A,period,entries⟩) :
    n ≤ source.length ∧ 0 < period ∧ period.size ≤ source.length^3+1 ∧
      ∀ s t, ((entries.get s).get t).2 ≤ period := by
  rw [MeasuredDistanceCoordinates.prepare_reached] at found
  obtain ⟨⟨m,B,w⟩,parsed,matchFound⟩ := Option.map_eq_some_iff.mp found
  cases matchFound
  let binary := (MeasuredPotentialPeriod.evaluate w).1
  have samePeriod : value binary = RationalComputedPotential.period w :=
    MeasuredPotentialPeriod.evaluate_value w
  have periodPos : 0 < value binary := by
    rw [samePeriod]
    exact RationalComputedPotential.period_positive w
  have width := (Nat.size_le.mpr (value_lt binary)).trans (MeasuredPotentialPeriod.evaluate_width parsed)
  refine ⟨(MeasuredRescaleWire.unpack_fields parsed).1,?_,?_,?_⟩
  · simpa only [decode_value] using periodPos
  · simpa only [decode_value] using width
  · intro s t
    rw [MeasuredDistanceCoordinates.build_value,decode_value]
    let coordinate := MeasuredClippedCoordinate.clipped (RationalSparsestEdgeDistances.distance A w (s,t))
    have clipped : coordinate ≤ 1 := min_le_left _ _
    have scaled : (value binary : ℚ≥0)*coordinate ≤ (value binary : ℚ≥0)*1 := by gcongr
    simpa only [mul_one,Nat.floor_natCast] using Nat.floor_le_floor scaled

/-- Malformed inputs retain the existing refusal. Successful inputs return
exactly the prior ordered list of original-arc cuts and the combined fee. -/
def familyOnSourcePaid (source : Bits) : Option (Σ n, FamilyOutput n) × Nat :=
  let reached := prepare source
  match found : reached.1 with
  | none => (none,reached.2+4)
  | some ⟨n,A,period,entries⟩ =>
    let binary := encode period
    have positive : 0 < value binary.1 := by
      rw [encode_value]
      exact (preparedFacts found).2.1
    let cuts := MeasuredGroupedBandFamily.family A binary.1 period (encode_value period).symm positive
      (fun s t => ((entries.get s).get t).1) (fun s t => ((entries.get s).get t).2)
    (some ⟨n,cuts.1⟩,reached.2+binary.2+cuts.2+4)

theorem familyOnSourcePaid_value (source : Bits) :
    (familyOnSourcePaid source).1 = (familyOnSource source).1 := by
  rw [DistancePotentialCover.Grouped.familyOnSource_foldr]
  unfold familyOnSourcePaid
  dsimp only
  split
  · rename_i found
    rw [found]
    rfl
  · rename_i n A period entries found
    conv_rhs => rw [found,Option.map_some]
    simp only [MeasuredGroupedBandFamily.family_value,encode_value]

def budget (bits : Nat) : Nat :=
  MeasuredDistanceCoordinates.prepareBudget bits+16*(bits^3+2)^2+
    MeasuredGroupedBandFamily.budget bits bits (bits^3+1)+4

theorem familyOnSourcePaid_paid (source : Bits) : (familyOnSourcePaid source).2 ≤ budget source.length := by
  have prep := MeasuredDistanceCoordinates.prepare_paid source
  unfold familyOnSourcePaid
  dsimp only
  split
  · unfold budget
    omega
  · rename_i n A period entries found
    obtain ⟨vertices,positive,width,clipped⟩ := preparedFacts found
    let binary := encode period
    let flag := fun s t : Fin n => ((entries.get s).get t).1
    let coords := fun s t : Fin n => ((entries.get s).get t).2
    have fits : binary.1.length ≤ source.length^3+1 := by
      simpa only [binary,encode_bits,Nat.size_eq_bits_len] using width
    have binaryPositive : 0 < value binary.1 := by
      simpa only [binary,encode_value] using positive
    have cells (s t : Fin n) : (coords s t).size ≤ source.length^3+1 :=
      (Nat.size_le_size (clipped s t)).trans width
    have packed := (encode_paid period).trans (Nat.mul_le_mul_left 16
      (Nat.pow_le_pow_left (Nat.add_le_add_right width 1) 2))
    have cutWork := (MeasuredGroupedBandFamily.family_paid A binary.1 period (encode_value period).symm
      binaryPositive flag coords fits cells).trans
      (MeasuredGroupedBandFamily.budget_mono vertices
        ((MeasuredThresholdSignatures.groupCount_le flag).trans vertices) (Nat.le_refl _))
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add prep packed) cutWork) 4

end DirectedFlowCutGap.MeasuredGroupedFamilyWire
