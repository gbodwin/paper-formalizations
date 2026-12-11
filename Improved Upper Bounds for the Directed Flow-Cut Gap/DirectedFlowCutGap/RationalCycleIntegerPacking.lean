import DirectedFlowCutGap.RationalWeightedCycleFamily
import DirectedFlowCutGap.UniformRationalCycleFactor

/-! Use a common multiple of the original denominators. For a nontrivial rational
cycle, the sum of the cleared lengths is itself a common denominator
for the normalized lengths. -/
namespace DirectedFlowCutGap.RationalCycleIntegerPacking

open scoped NNRat BigOperators
open BinaryArithmetic (value)
open BinaryRational (Fraction decode)
open WeightedCycleThresholdCut (mass)
open UniformRationalCycleFactor (threshold threshold_spec)

def weights {n : ℕ} (input : Vector Fraction n) (i : Fin n) : ℚ≥0 := (decode (input.get i)).value

def commonDenominator {n : ℕ} (input : Vector Fraction n) : ℕ := ∏ i : Fin n, value (input.get i).den

theorem denominator_positive {n : ℕ} (input : Vector Fraction n) : 0 < commonDenominator input :=
  Finset.prod_pos fun i _ => (input.get i).den_pos

def cleared {n : ℕ} (input : Vector Fraction n) (i : Fin n) : ℕ :=
  (commonDenominator input/value (input.get i).den)*value (input.get i).num

theorem cleared_value {n : ℕ} (input : Vector Fraction n) (i : Fin n) :
    (cleared input i : ℚ≥0) = (commonDenominator input : ℚ≥0)*weights input i := by
  let d := value (input.get i).den
  have positive : (0 : ℚ≥0) < d := by exact_mod_cast (input.get i).den_pos
  have divides : d ∣ commonDenominator input :=
    Finset.dvd_prod_of_mem (fun j : Fin n => value (input.get j).den) (Finset.mem_univ i)
  change (cleared input i : ℚ≥0) = (commonDenominator input : ℚ≥0)*((value (input.get i).num : ℚ≥0)/d)
  rw [← mul_div_assoc,eq_div_iff positive.ne']
  have cross : cleared input i * d = commonDenominator input * value (input.get i).num := by
    change (commonDenominator input/d)*value (input.get i).num*d = _
    rw [Nat.mul_right_comm,Nat.div_mul_cancel divides]
  exact_mod_cast cross

def totalNumerator {n : ℕ} (input : Vector Fraction n) : ℕ := ∑ i, cleared input i

theorem total_value {n : ℕ} (input : Vector Fraction n) :
    RationalWeightedCycleFamily.total (weights input) = (totalNumerator input : ℚ≥0)/commonDenominator input := by
  have positive : (0 : ℚ≥0) < commonDenominator input := by exact_mod_cast denominator_positive input
  rw [eq_div_iff positive.ne']
  unfold totalNumerator RationalWeightedCycleFamily.total
  rw [Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [cleared_value,mul_comm]

theorem target_eq {n : ℕ} (input : Vector Fraction n) (positive : 0 < totalNumerator input) :
    threshold (commonDenominator input) (totalNumerator input) = ⌈RationalWeightedCycleFamily.total (weights input)⌉₊ := by
  have denPositive : (0 : ℚ≥0) < commonDenominator input := by exact_mod_cast denominator_positive input
  have characterized (l : ℕ) : threshold (commonDenominator input) (totalNumerator input) ≤ l ↔
      ⌈RationalWeightedCycleFamily.total (weights input)⌉₊ ≤ l := by
    rw [threshold_spec (denominator_positive input) positive,Nat.ceil_le,total_value,div_le_iff₀ denPositive]
    exact_mod_cast Iff.rfl
  exact le_antisymm ((characterized _).mpr (Nat.le_refl _)) ((characterized _).mp (Nat.le_refl _))

structure Packed (n : ℕ) where
  denominator : ℕ
  numerator : Fin n → ℕ

/-- The denominator is the total of the cleared input lengths. -/
def pack {n : ℕ} (input : Vector Fraction n) : Option (Packed n) :=
  let d := commonDenominator input
  let s := totalNumerator input
  if s < d then none
  else some ⟨s,fun i => threshold d s * cleared input i⟩

theorem pack_none {n : ℕ} (input : Vector Fraction n) :
    pack input = none ↔ RationalWeightedCycleFamily.total (weights input) < 1 := by
  have positive : (0 : ℚ≥0) < commonDenominator input := by exact_mod_cast denominator_positive input
  rw [total_value,div_lt_iff₀ positive,one_mul]
  simp only [pack]
  split
  · rename_i small
    exact ⟨fun _ => by exact_mod_cast small,fun _ => rfl⟩
  · rename_i large
    constructor
    · intro impossible
      cases impossible
    · intro below
      exact (large (by exact_mod_cast below)).elim

theorem pack_sound {n : ℕ} [NeZero n] (input : Vector Fraction n) {ready : Packed n} (found : pack input = some ready) :
    1 ≤ RationalWeightedCycleFamily.total (weights input) ∧
    0 < ready.denominator ∧ ready.denominator ∣ mass ready.numerator n ∧
    ∀ i, (ready.numerator i : ℚ≥0)/ready.denominator = RationalWeightedCycleFamily.scale (weights input)*weights input i := by
  simp only [pack] at found
  split at found
  · contradiction
  · rename_i enough
    have denNat := denominator_positive input
    have posNat : 0 < totalNumerator input := denNat.trans_le (Nat.le_of_not_gt enough)
    have denPositive : (0 : ℚ≥0) < commonDenominator input := by exact_mod_cast denNat
    have pos : (0 : ℚ≥0) < totalNumerator input := by exact_mod_cast posNat
    have large : 1 ≤ RationalWeightedCycleFamily.total (weights input) := by
      rw [total_value,le_div_iff₀ denPositive,one_mul]
      exact_mod_cast Nat.le_of_not_gt enough
    cases found
    have sum_all (f : Fin n → ℕ) : mass f n = ∑ i, f i := by
      unfold mass
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ => f (Fin.ofNat n j)) n]
      congr 1
      funext i
      rw [show Fin.ofNat n i.val = i by apply Fin.ext; simp]
    refine ⟨large,posNat,?_,?_⟩
    · rw [sum_all,← Finset.mul_sum]
      exact dvd_mul_left _ _
    · intro i
      change ((threshold (commonDenominator input) (totalNumerator input)*cleared input i : ℕ) : ℚ≥0)/
        totalNumerator input = RationalWeightedCycleFamily.scale (weights input)*weights input i
      rw [Nat.cast_mul,target_eq input posNat,cleared_value]
      simp only [RationalWeightedCycleFamily.scale,total_value]
      field_simp

end DirectedFlowCutGap.RationalCycleIntegerPacking
