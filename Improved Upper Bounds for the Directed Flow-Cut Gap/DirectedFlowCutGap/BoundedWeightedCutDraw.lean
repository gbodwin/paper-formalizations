import DirectedFlowCutGap.RawWeightedMasses

/-! Finite fair-bit weighted selection with explicit failure probability. -/
namespace DirectedFlowCutGap.BoundedWeightedCutDraw

open scoped BigOperators NNReal ENNReal
open RawNonnegativeRational (Code)
open IntegerWeightedChoice (total selectedMass choose)
open RawWeightedMasses (encode selectedValue)
open BoundedBitRejection (Tape run)
open FiniteAmplification (probability expectedCost)

variable {A : Type*}

def tickets (xs : List (A × Code)) : ℕ := total (encode xs).2

def select (xs : List (A × Code)) (ticket : Option (Fin (tickets xs))) : Option A :=
  ticket.bind fun u => choose (encode xs).2 u.val

def draw (xs : List (A × Code)) (T : ℕ) (tape : Tape (tickets xs) T) : Option A :=
  select xs (run (tickets xs) T tape).value

theorem draw_supported (xs : List (A × Code)) (T : ℕ) (tape : Tape (tickets xs) T)
    {answer : A} (found : draw xs T tape = some answer) :
    answer ∈ xs.map Prod.fst := by
  unfold draw select at found
  cases ticket : (run (tickets xs) T tape).value with
  | none => simp [ticket] at found
  | some u =>
    have below : u.val < total (encode xs).2 := u.isLt
    obtain ⟨a,w,picks,member,_⟩ := IntegerWeightedChoice.choose_some below
    have answerEq : a = answer := by simpa [ticket,picks] using found
    subst answer
    rw [← RawWeightedMasses.encode_labels xs]
    exact List.mem_map.mpr ⟨(a,w),member,rfl⟩

noncomputable section
open BitSamplerCoupling (probability_eq_expected_indicator)

def outputLaw [Fintype A] (xs : List (A × Code)) (T : ℕ) : PMF (Option A) :=
  (BoundedBitRejection.tapeLaw (tickets xs) T).map (draw xs T)

theorem outputLaw_eq [Fintype A] (xs : List (A × Code)) (T : ℕ) :
    outputLaw xs T = (BoundedBitRejection.law (tickets xs) T).map (select xs) := by
  unfold outputLaw
  rw [← BoundedBitRejection.run_law]
  simp only [PMF.map_comp,Function.comp_def]
  rfl

theorem bits_le_normalized (xs : List (A × Code)) (T B : ℕ) (tape : Tape (tickets xs) T)
    (normalized : selectedValue xs (fun _ => true) = 1)
    (bounded : ∀ x ∈ xs, x.2.Bounded B) :
    (run (tickets xs) T tape).bits ≤ (xs.length*B+1)*T := by
  have positive : 0 < tickets xs :=
    RawWeightedMasses.encode_total_positive xs (by rw [normalized]; exact one_pos)
  have size : tickets xs ≤ 2^(xs.length*B) := by
    have equal : tickets xs = (encode xs).1 := by
      have formula := RawWeightedMasses.encode_total xs
      rw [normalized,mul_one] at formula
      change total (encode xs).2 = _
      exact_mod_cast formula
    rw [equal]
    exact (RawWeightedMasses.encode_bounded xs B bounded).1
  have floor : 2^(tickets xs).log2 ≤ tickets xs := ((Nat.log2_eq_iff positive.ne').mp rfl).1
  have logBound : (tickets xs).log2 ≤ xs.length*B :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (floor.trans size)
  exact (BoundedBitRejection.run_bits_le _ _ tape).trans
    (Nat.mul_le_mul_right T (Nat.add_le_add_right logBound 1))

theorem event_probability [Fintype A] (xs : List (A × Code)) (T : ℕ) (event : A → Bool) :
    probability (outputLaw xs T) (fun x => x.any event = true) =
      (1 - (BoundedBitRejection.law (tickets xs) T none).toReal) *
        (selectedValue xs event / selectedValue xs (fun _ => true)) := by
  classical
  let D := tickets xs
  let fails := (BoundedBitRejection.law D T none).toReal
  rw [outputLaw_eq,probability_eq_expected_indicator,FiniteAmplification.expectedCost_map]
  unfold expectedCost
  rw [Fintype.sum_option]
  simp only [select,Option.bind,Option.any_none,Bool.false_eq_true,ite_false,
    mul_zero,zero_add,BoundedBitRejection.law_some_toReal,← Finset.mul_sum]
  have counted :
      (∑ u : Fin D, if (choose (encode xs).2 u.val).any event = true then (1 : ℝ) else 0) =
        (selectedMass (encode xs).2 event : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun u => if (choose (encode xs).2 u).any event then (1 : ℝ) else 0) D]
    exact_mod_cast IntegerWeightedChoice.selection_count (encode xs).2 event
  calc
    _ = ((1-fails)/(D : ℝ)) * (∑ u : Fin D,
        if (choose (encode xs).2 u.val).any event = true then (1 : ℝ) else 0) := by
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      by_cases hit : (choose (encode xs).2 u.val).any event = true
      · simp [hit]
      · simp [hit]
    _ = _ := by
      rw [counted,← RawWeightedMasses.encode_ratio]
      dsimp only [fails,D,tickets]
      ring

end
end DirectedFlowCutGap.BoundedWeightedCutDraw
