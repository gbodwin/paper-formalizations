import DirectedFlowCutGap.MeasuredWeightedTicketDrawLaw
import DirectedFlowCutGap.RationalUpperFactorDraw

/-! Transport the measured label law to certified cuts via an explicit label interpretation. -/
namespace DirectedFlowCutGap.MeasuredWeightedCertificateCut

open BinaryArithmetic
open BinaryRational (Fraction)
open BinaryWeightedMasses (encode sourceMeaning)
open MeasuredWeightedTicketDrawLaw (outputValue)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open CompactExactCutLaw (Edge)

private def relabel {A B X : Type} (f : A → B) (table : List (A × X)) : List (B × X) :=
  table.map fun (label,weight) => (f label,weight)

private theorem scale_relabel {A B : Type} (f : A → B) (d : ℕ) (xs : List (A × ℕ)) :
    RawWeightedMasses.scale d (relabel f xs) = relabel f (RawWeightedMasses.scale d xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x; simp [RawWeightedMasses.scale,relabel]

private theorem encode_relabel {A B : Type} (f : A → B) (xs : List (A × RawNonnegativeRational.Code)) :
    RawWeightedMasses.encode (relabel f xs) =
      ((RawWeightedMasses.encode xs).1,relabel f (RawWeightedMasses.encode xs).2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨label,mass⟩
    change (mass.den*(RawWeightedMasses.encode (relabel f xs)).1,
      (f label,mass.num*(RawWeightedMasses.encode (relabel f xs)).1)::
        RawWeightedMasses.scale mass.den (RawWeightedMasses.encode (relabel f xs)).2) =
      (mass.den*(RawWeightedMasses.encode xs).1,
      (f label,mass.num*(RawWeightedMasses.encode xs).1)::
        relabel f (RawWeightedMasses.scale mass.den (RawWeightedMasses.encode xs).2))
    rw [ih]
    exact congrArg (fun tail => (mass.den*(RawWeightedMasses.encode xs).1,
      (f label,mass.num*(RawWeightedMasses.encode xs).1)::tail)) (scale_relabel f mass.den _)

private theorem total_relabel {A B : Type} (f : A → B) (xs : List (A × ℕ)) :
    IntegerWeightedChoice.total (relabel f xs) = IntegerWeightedChoice.total xs := by
  simp [IntegerWeightedChoice.total,relabel,List.map_map,Function.comp_def]

private theorem choose_relabel {A B : Type} (f : A → B) (xs : List (A × ℕ)) (u : ℕ) :
    IntegerWeightedChoice.choose (relabel f xs) u = (IntegerWeightedChoice.choose xs u).map f := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨label,mass⟩
    simp only [relabel,List.map_cons,IntegerWeightedChoice.choose]
    change (if u < mass then some (f label) else IntegerWeightedChoice.choose (relabel f xs) (u-mass)) =
      (if u < mass then some label else IntegerWeightedChoice.choose xs (u-mass)).map f
    split
    · rfl
    · exact ih _

private theorem map_weighted_law {A B : Type} (f : A → B)
    (xs : List (A × RawNonnegativeRational.Code)) (T : ℕ) :
    ((BoundedBitRejection.tapeLaw (BoundedWeightedCutDraw.tickets xs) T).map
      (BoundedWeightedCutDraw.draw xs T)).map (Option.map f) =
    (BoundedBitRejection.tapeLaw (BoundedWeightedCutDraw.tickets (relabel f xs)) T).map
      (BoundedWeightedCutDraw.draw (relabel f xs) T) := by
  let n := BoundedWeightedCutDraw.tickets xs
  let kt := BoundedWeightedCutDraw.tickets (relabel f xs)
  have same : kt = n := by
    unfold kt n BoundedWeightedCutDraw.tickets
    rw [encode_relabel]
    exact total_relabel f _
  let select (m : ℕ) (table : List (B × ℕ)) (ticket : Option (Fin m)) :=
    ticket.bind fun u => IntegerWeightedChoice.choose table u.val
  have move (m : ℕ) (h : m = n) (table : List (B × ℕ)) :
      (BoundedBitRejection.law m T).map (select m table) =
        (BoundedBitRejection.law n T).map (select n table) := by subst m; rfl
  have selectLaw {C : Type} (table : List (C × RawNonnegativeRational.Code)) :
      (BoundedBitRejection.tapeLaw (BoundedWeightedCutDraw.tickets table) T).map
        (BoundedWeightedCutDraw.draw table T) =
      (BoundedBitRejection.law (BoundedWeightedCutDraw.tickets table) T).map
        (BoundedWeightedCutDraw.select table) := by
    rw [← BoundedBitRejection.run_law,PMF.map_comp]
    rfl
  rw [selectLaw,selectLaw]
  simp only [PMF.map_comp,Function.comp_def]
  change (BoundedBitRejection.law n T).map (fun i => (BoundedWeightedCutDraw.select xs i).map f) =
    (BoundedBitRejection.law kt T).map (select kt (RawWeightedMasses.encode (relabel f xs)).2)
  rw [move kt same,encode_relabel]
  congr 1
  funext i
  cases i with
  | none => rfl
  | some u => exact (choose_relabel f _ u.val).symm

/-- Use a supplied representation of an accepted certificate at the literal tape entry. -/
def drawChecked {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (xs : List (Bits × Fraction)) (labels : ℕ → Finset (Edge n)) (fuel tape : Bits) :
    Option (Finset (Edge n)) :=
  if RationalUpperFactorCertificate.check A w factor cut mass &&
      decide (relabel labels (sourceMeaning xs) = RationalUpperFactorDraw.data cut mass) then
    (outputValue xs fuel tape).map labels
  else none

noncomputable section

theorem checked_cut_law {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (xs : List (Bits × Fraction)) (labels : ℕ → Finset (Edge n)) (fuel : Bits) (q : ℕ)
    (meaning : (sourceMeaning xs).map (fun item => (labels item.1,item.2)) =
      RationalUpperFactorDraw.data cut mass)
    (normalized : RawWeightedMasses.selectedValue (sourceMeaning xs) (fun _ => true) = 1)
    (enough : FairBitWords.width (value (encode xs).denominator) * value fuel ≤ q)
    (accepted : RationalUpperFactorCertificate.check A w factor cut mass = true) :
    (EncodedSolverBits.fairTape q).map (fun tape => (outputValue xs fuel tape).map labels) =
      RationalUpperFactorDraw.law A w factor (value fuel) cut mass := by
  have dataEq : relabel labels (sourceMeaning xs) = RationalUpperFactorDraw.data cut mass := meaning
  calc
    _ = ((EncodedSolverBits.fairTape q).map (outputValue xs fuel)).map (Option.map labels) := (PMF.map_comp ..).symm
    _ = _ := by
      rw [MeasuredWeightedTicketDrawLaw.literal_normalized_law xs fuel q normalized enough,
        map_weighted_law, dataEq]
      unfold RationalUpperFactorDraw.law
      congr 1
      funext tape
      simp only [RationalUpperFactorDraw.draw,accepted,ite_true]

private theorem normalized_source {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (xs : List (Bits × Fraction)) (labels : ℕ → Finset (Edge n))
    (meaning : relabel labels (sourceMeaning xs) = RationalUpperFactorDraw.data cut mass)
    (accepted : RationalUpperFactorCertificate.check A w factor cut mass = true) :
    RawWeightedMasses.selectedValue (sourceMeaning xs) (fun _ => true) = 1 := by
  obtain ⟨_,_,nonnegative,normalized,_⟩ := of_decide_eq_true accepted
  have same : RawWeightedMasses.selectedValue (sourceMeaning xs) (fun _ => true) =
      RawWeightedMasses.selectedValue (relabel labels (sourceMeaning xs)) (fun _ => true) := by
    unfold relabel RawWeightedMasses.selectedValue
    simp [List.map_map,Function.comp_def]
  rw [same,meaning]
  simp only [RawWeightedMasses.selectedValue,RationalUpperFactorDraw.data,List.map_ofFn,List.sum_ofFn,
    Function.comp_def,RawNonnegativeRational.Code.value_ofNNRat,ite_true]
  calc
    _ = ∑ i, (mass i : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      change ((max (mass i) 0 : ℚ) : ℝ) = (mass i : ℝ)
      rw [max_eq_left (nonnegative i)]
    _ = 1 := by exact_mod_cast normalized

theorem drawChecked_law {n s : ℕ} (A : Adjacency n) (w : Weights n) (factor : ℕ)
    (cut : Fin s → Finset (Edge n)) (mass : Fin s → ℚ)
    (xs : List (Bits × Fraction)) (labels : ℕ → Finset (Edge n)) (fuel : Bits) (q : ℕ)
    (meaning : (sourceMeaning xs).map (fun item => (labels item.1,item.2)) =
      RationalUpperFactorDraw.data cut mass)
    (enough : FairBitWords.width (value (encode xs).denominator) * value fuel ≤ q)
    (accepted : RationalUpperFactorCertificate.check A w factor cut mass = true) :
    (EncodedSolverBits.fairTape q).map (drawChecked A w factor cut mass xs labels fuel) =
      RationalUpperFactorDraw.law A w factor (value fuel) cut mass := by
  have dataEq : relabel labels (sourceMeaning xs) = RationalUpperFactorDraw.data cut mass := meaning
  have normalized := normalized_source A w factor cut mass xs labels dataEq accepted
  have outputs : drawChecked A w factor cut mass xs labels fuel =
      fun tape => (outputValue xs fuel tape).map labels := by
    funext tape
    simp [drawChecked,accepted,dataEq]
  rw [outputs]
  exact checked_cut_law A w factor cut mass xs labels fuel q meaning normalized enough accepted

end
end DirectedFlowCutGap.MeasuredWeightedCertificateCut
