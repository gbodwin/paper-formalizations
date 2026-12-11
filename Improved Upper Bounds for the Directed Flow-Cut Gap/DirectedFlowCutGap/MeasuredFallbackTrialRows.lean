import DirectedFlowCutGap.MeasuredBinaryElimination
import DirectedFlowCutGap.MeasuredUnitBudgetPreparation
import DirectedFlowCutGap.StoredCorridorCutMask

/-! Build signed trial rows from stored edge weights. Scale each support
coordinate once per trial and reuse that product for every cut. -/
namespace DirectedFlowCutGap.MeasuredFallbackTrialRows

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalWeight)
open BinaryRational (Fraction StoredBounded)
open MeasuredSignedRational (SignedFraction)
open MeasuredRationalRows (Row)
open RawNonnegativeRational (Code)

private def positive (a : Fraction) : SignedFraction := ⟨false,a⟩

private theorem positive_value (a : Fraction) :
    MeasuredSignedRational.decode (positive a) = ((BinaryRational.decode a).value : ℚ) := by
  simp [positive,MeasuredSignedRational.decode,BinarySigned.decode,Code.value,BinaryRational.decode,NNRat.cast_div]

private def one : SignedFraction := positive BinaryRational.one

private theorem one_value : MeasuredSignedRational.decode one = 1 := by
  rw [one,positive_value,BinaryRational.decode_one,Code.value_one,NNRat.cast_one]

private def bit (flag : Bool) : SignedFraction := if flag then one else MeasuredSignedRational.zero

private theorem bit_value (flag : Bool) : MeasuredSignedRational.decode (bit flag) = if flag then 1 else 0 := by
  cases flag <;> simp [bit,one_value,MeasuredSignedRational.zero_value]

private def nonnegative {m : Nat} (i : Fin m) : Row m :=
  ⟨Vector.ofFn fun j => bit (decide (j=i)),MeasuredSignedRational.zero⟩

private theorem nonnegative_value {m : Nat} (i : Fin m) :
    (nonnegative i).decode = ⟨fun j => if j=i then 1 else 0,0⟩ := by
  simp [nonnegative,Row.decode,bit_value,MeasuredSignedRational.zero_value]

private def fees {m : Nat} {α : Type} (slots : Vector (α × Nat) m) : Nat := (slots.toList.map Prod.snd).sum

private theorem fees_paid {m cap : Nat} {α : Type} (f : Fin m → α × Nat) (fit : ∀ i, (f i).2 ≤ cap) :
    fees (Vector.ofFn f) ≤ m*cap := by
  let xs := (List.ofFn f).map Prod.snd
  have each : ∀ fee ∈ xs, fee ≤ cap := by
    intro fee member
    obtain ⟨slot,seen,rfl⟩ := List.mem_map.mp member
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp seen
    exact fit i
  simpa only [fees,Vector.toList_ofFn,xs,List.length_map,List.length_ofFn,nsmul_eq_mul,Nat.cast_id] using
    List.sum_le_length_nsmul xs cap each

private theorem mapped_get {m : Nat} {α : Type} (f : Fin m → α × Nat) (i : Fin m) :
    ((Vector.ofFn f).map Prod.fst).get i = (f i).1 := by
  change ((Vector.ofFn f).map Prod.fst)[i.val] = _
  rw [Vector.getElem_map,Vector.getElem_ofFn]

private def entry (flag : Bool × Nat) (scaled : SignedFraction) : SignedFraction × Nat :=
  let cost := MeasuredSignedRational.sub (bit flag.1) scaled
  (cost.1,flag.2+cost.2)

private def trialRow {n m : Nat} (coordinates : Fin m → Edge n) (scaled : Vector SignedFraction m)
    (lookup : Edge n → Bool × Nat) : Row m × Nat :=
  let costs := Vector.ofFn fun i => entry (lookup (coordinates i)) (scaled.get i)
  (⟨costs.map Prod.fst,MeasuredSignedRational.negate one⟩,fees costs)

private theorem trialRow_value {n m : Nat} (coordinates : Fin m → Edge n) (scaled : Vector SignedFraction m)
    (lookup : Edge n → Bool × Nat) : (trialRow coordinates scaled lookup).1.decode =
    ⟨fun i => (if (lookup (coordinates i)).1 then 1 else 0)-MeasuredSignedRational.decode (scaled.get i),-1⟩ := by
  simp only [trialRow,Row.decode,mapped_get,entry,MeasuredSignedRational.sub_value,
    bit_value,MeasuredSignedRational.negate_value,one_value]

private def factorWord (factor : Nat) := BinaryRawRational.encode (Code.ofNat factor)

private def scaledWeights {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (factor : SignedFraction) : Vector (SignedFraction × Nat) m :=
  Vector.ofFn fun i => MeasuredSignedRational.mul factor
    (positive (MeasuredUnitBudgetPreparation.arcFraction A w (coordinates i)))

private def buildStored {n m : Nat} {Cut : Type} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (lookup : Cut → Edge n → Bool × Nat) (cuts : List Cut) (encoded : Fraction × Nat) : List (Row m) × Nat :=
  let weights := scaledWeights A w coordinates (positive encoded.1)
  let violated := cuts.map (fun cut => trialRow coordinates (weights.map Prod.fst) (lookup cut))
  ((List.finRange m).map nonnegative ++ violated.map Prod.fst,encoded.2+fees weights+(violated.map Prod.snd).sum)

private def buildUsing {n m : Nat} {Cut : Type} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (lookup : Cut → Edge n → Bool × Nat) (cuts : List Cut) (factor : Nat) : List (Row m) × Nat :=
  buildStored A w coordinates lookup cuts (factorWord factor)

private def rawFactor (word : BinaryArithmetic.Bits) : Fraction := ⟨word,[true],by decide⟩

private theorem rawFactor_value (word : BinaryArithmetic.Bits) :
    (BinaryRational.decode (rawFactor word)).value = (BinaryArithmetic.value word : ℚ≥0) := by
  simp [rawFactor,BinaryRational.decode,Code.value,BinaryArithmetic.value]

def build {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (cuts : List (Finset (Edge n))) (factor : Nat) : List (Row m) × Nat :=
  buildUsing A w coordinates (fun cut e => (decide (e ∈ cut),0)) cuts factor

def buildMasks {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (factor : Nat) : List (Row m) × Nat :=
  buildUsing A w coordinates StoredCorridorCutMask.read cuts factor

/-- The factor numerator is already a binary word. Its denominator
is one, and no conversion to a host natural is used for these rows. -/
def buildMasksWord {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (factor : BinaryArithmetic.Bits) : List (Row m) × Nat :=
  buildStored A w coordinates StoredCorridorCutMask.read cuts (rawFactor factor,0)

private theorem buildStored_value {n m : Nat} {Cut : Type} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (lookup : Cut → Edge n → Bool × Nat) (cuts : List Cut) (encoded : Fraction × Nat) (factor : Nat)
    (exact : (BinaryRational.decode encoded.1).value = (factor : ℚ≥0)) :
    (buildStored A w coordinates lookup cuts encoded).1.map Row.decode =
    ((List.finRange m).map fun i => (⟨fun j => if j=i then 1 else 0,0⟩ : RationalFourierMotzkin.Row m)) ++
    cuts.map (fun X => ⟨fun j => (if (lookup X (coordinates j)).1 then 1 else 0)-
      (factor : ℚ)*(originalWeight A w (coordinates j) : ℚ),-1⟩) := by
  simp only [buildStored,List.map_append,List.map_map,Function.comp_def,nonnegative_value,trialRow_value,scaledWeights,
    mapped_get,MeasuredSignedRational.mul_value,positive_value,exact,
    NNRat.cast_natCast,MeasuredUnitBudgetPreparation.arcFraction_value]

private theorem buildUsing_value {n m : Nat} {Cut : Type} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (lookup : Cut → Edge n → Bool × Nat) (cuts : List Cut) (factor : Nat) :
    (buildUsing A w coordinates lookup cuts factor).1.map Row.decode =
    ((List.finRange m).map fun i => (⟨fun j => if j=i then 1 else 0,0⟩ : RationalFourierMotzkin.Row m)) ++
    cuts.map (fun X => ⟨fun j => (if (lookup X (coordinates j)).1 then 1 else 0)-
      (factor : ℚ)*(originalWeight A w (coordinates j) : ℚ),-1⟩) :=
  buildStored_value A w coordinates lookup cuts (factorWord factor) factor (by
    simp only [factorWord,BinaryRawRational.encode_value,Code.value_ofNat])

theorem build_value {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (cuts : List (Finset (Edge n))) (factor : Nat) :
    (build A w coordinates cuts factor).1.map Row.decode =
    ((List.finRange m).map fun i => (⟨fun j => if j=i then 1 else 0,0⟩ : RationalFourierMotzkin.Row m)) ++
    cuts.map (fun X => ⟨fun j => (if coordinates j ∈ X then 1 else 0)-
      (factor : ℚ)*(originalWeight A w (coordinates j) : ℚ),-1⟩) := by
  simp only [build,buildUsing_value,decide_eq_true_eq]

theorem buildMasks_value {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (factor : Nat) :
    (buildMasks A w coordinates cuts factor).1.map Row.decode =
      (build A w coordinates (cuts.map StoredCorridorCutMask.toCut) factor).1.map Row.decode := by
  simp only [buildMasks,buildUsing_value,build_value,List.map_map,Function.comp_def,StoredCorridorCutMask.mem_toCut]

theorem build_length {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (cuts : List (Finset (Edge n))) (factor : Nat) : (build A w coordinates cuts factor).1.length = m+cuts.length := by
  simp [build,buildUsing,buildStored]

theorem buildMasks_length {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (factor : Nat) : (buildMasks A w coordinates cuts factor).1.length =
      m+cuts.length := by simp [buildMasks,buildUsing,buildStored]

private theorem bit_width (flag : Bool) {B : Nat} (positiveWidth : 1 ≤ B) : StoredBounded (bit flag).fields B := by
  cases flag
  · exact BinaryFractionalWalkBounds.stored_mono BinaryFractionalWalkBounds.zero_stored positiveWidth
  · constructor <;> simpa [bit,one,positive,BinaryRational.one] using positiveWidth


theorem buildMasksWord_value {n m : Nat} (A : Adjacency n) (w : Weights n) (coordinates : Fin m → Edge n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (word : BinaryArithmetic.Bits) :
    (buildMasksWord A w coordinates cuts word).1.map Row.decode =
      (buildMasks A w coordinates cuts (BinaryArithmetic.value word)).1.map Row.decode := by
  unfold buildMasksWord buildMasks
  rw [buildStored_value A w coordinates StoredCorridorCutMask.read cuts _ _ (rawFactor_value word)]
  exact (buildUsing_value A w coordinates StoredCorridorCutMask.read cuts (BinaryArithmetic.value word)).symm

private theorem paid_trial {n m B R : Nat} (coords : Fin m → Edge n) (scaled : Vector SignedFraction m)
    (lookup : Edge n → Bool × Nat) (Bpos : 1 ≤ B) (fields : ∀ i, StoredBounded (scaled.get i).fields B)
    (lookupPaid : ∀ e, (lookup e).2 ≤ R) :
    (trialRow coords scaled lookup).1.Fits (3*B+2) ∧
      (trialRow coords scaled lookup).2 ≤ m*(R+MeasuredSignedRational.stepBudget B) := by
  let cell := fun i => entry (lookup (coords i)) (scaled.get i)
  have localBounds (i) := MeasuredSignedRational.sub_bounds (bit_width (lookup (coords i)).1 Bpos) (fields i)
  have oneFit : StoredBounded one.fields (3*B+2) := bit_width true (by omega)
  refine ⟨⟨oneFit,?_⟩,fees_paid cell (fun i => Nat.add_le_add (lookupPaid _) (localBounds i).2)⟩
  intro i
  simpa only [trialRow,mapped_get,entry] using (localBounds i).1

def outputWidth (width : Nat) : Nat := 3*(3*(width+1)+2)+2

def budgetUsing (m cuts width readFee : Nat) : Nat :=
  40*(width+2)^2+m*MeasuredSignedRational.stepBudget (width+1)+
    cuts*(m*(readFee+MeasuredSignedRational.stepBudget (3*(width+1)+2)))

def budget (m cuts width : Nat) : Nat := budgetUsing m cuts width 0

private theorem buildStored_paid {n m width readFee : Nat} {Cut : Type} (A : Adjacency n) (w : Weights n) (coords : Fin m → Edge n)
    (lookup : Cut → Edge n → Bool × Nat) (cuts : List Cut) (encoded : Fraction × Nat) (Bpos : 1 ≤ width)
    (factorFit : StoredBounded (positive encoded.1).fields (width+1)) (factorWork : encoded.2 ≤ 40*(width+2)^2)
    (lookupPaid : ∀ cut e, (lookup cut e).2 ≤ readFee)
    (fit : ∀ i, StoredBounded w[(coords i).1.val][(coords i).2.val] width) :
    (∀ row ∈ (buildStored A w coords lookup cuts encoded).1, row.Fits (outputWidth width)) ∧
      (buildStored A w coords lookup cuts encoded).2 ≤ budgetUsing m cuts.length width readFee := by
  let scaled := scaledWeights A w coords (positive encoded.1)
  let allocated := cuts.map (fun cut => trialRow coords (scaled.map Prod.fst) (lookup cut))
  have cell (i) := MeasuredSignedRational.mul_bounds factorFit (b := positive (MeasuredUnitBudgetPreparation.arcFraction A w (coords i)))
    (BinaryFractionalWalkBounds.stored_mono (MeasuredUnitBudgetPreparation.arcFraction_stored A w (coords i) Bpos (fit i)) (Nat.le_succ _))
  have scaledFit (i : Fin m) : StoredBounded ((scaled.map Prod.fst).get i).fields (3*(width+1)+2) := by
    simpa only [scaled,scaledWeights,mapped_get] using (cell i).1
  have summed : fees scaled ≤ m*MeasuredSignedRational.stepBudget (width+1) :=
    fees_paid _ (fun i => (cell i).2)
  have row (X : Cut) := paid_trial coords (scaled.map Prod.fst) (lookup X) (by omega) scaledFit (lookupPaid X)
  refine ⟨?_,?_⟩
  · intro r member
    simp only [buildStored,List.mem_append,List.mem_map] at member
    rcases member with ⟨i,_,rfl⟩ | ⟨_,⟨X,_,rfl⟩,rfl⟩
    · refine ⟨BinaryFractionalWalkBounds.stored_mono BinaryFractionalWalkBounds.zero_stored (by unfold outputWidth; omega),?_⟩
      intro j
      change StoredBounded ((Vector.ofFn (fun j : Fin m => bit (decide (j=i))))[j.val]).fields (outputWidth width)
      rw [Vector.getElem_ofFn]
      exact bit_width (decide (j=i)) (show 1 ≤ outputWidth width by unfold outputWidth; omega)
    · exact (row X).1
  · let cutsFees := allocated.map Prod.snd
    have length : cutsFees.length=cuts.length := by simp [cutsFees,allocated]
    have each : ∀ fee ∈ cutsFees, fee ≤ m*(readFee+MeasuredSignedRational.stepBudget (3*(width+1)+2)) := by
      intro fee seen
      obtain ⟨part,listed,rfl⟩ := List.mem_map.mp seen
      obtain ⟨X,_,rfl⟩ := List.mem_map.mp listed
      exact (row X).2
    have total := List.sum_le_length_nsmul _ _ each
    rw [length,nsmul_eq_mul] at total
    exact Nat.add_le_add (Nat.add_le_add factorWork summed) total

private theorem buildUsing_paid {n m width readFee : Nat} {Cut : Type} (A : Adjacency n) (w : Weights n) (coords : Fin m → Edge n)
    (lookup : Cut → Edge n → Bool × Nat) (cuts : List Cut) (factor : Nat) (Bpos : 1 ≤ width) (factorFits : factor ≤ 2^width)
    (lookupPaid : ∀ cut e, (lookup cut e).2 ≤ readFee)
    (fit : ∀ i, StoredBounded w[(coords i).1.val][(coords i).2.val] width) :
    (∀ row ∈ (buildUsing A w coords lookup cuts factor).1, row.Fits (outputWidth width)) ∧
      (buildUsing A w coords lookup cuts factor).2 ≤ budgetUsing m cuts.length width readFee := by
  have code : (Code.ofNat factor).Bounded width := ⟨factorFits,Nat.one_le_two_pow⟩
  exact buildStored_paid A w coords lookup cuts (factorWord factor) Bpos
    (BinaryRawRational.encode_width code) (BinaryRawRational.encode_paid code) lookupPaid fit

theorem build_paid {n m width : Nat} (A : Adjacency n) (w : Weights n) (coords : Fin m → Edge n)
    (cuts : List (Finset (Edge n))) (factor : Nat) (Bpos : 1 ≤ width) (factorFits : factor ≤ 2^width)
    (fit : ∀ i, StoredBounded w[(coords i).1.val][(coords i).2.val] width) :
    (∀ row ∈ (build A w coords cuts factor).1, row.Fits (outputWidth width)) ∧
      (build A w coords cuts factor).2 ≤ budget m cuts.length width :=
  buildUsing_paid A w coords _ cuts factor Bpos factorFits (fun _ _ => le_rfl) fit

theorem buildMasks_paid {n m width : Nat} (A : Adjacency n) (w : Weights n) (coords : Fin m → Edge n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (factor : Nat) (Bpos : 1 ≤ width) (factorFits : factor ≤ 2^width)
    (fit : ∀ i, StoredBounded w[(coords i).1.val][(coords i).2.val] width) :
    (∀ row ∈ (buildMasks A w coords cuts factor).1, row.Fits (outputWidth width)) ∧
      (buildMasks A w coords cuts factor).2 ≤ budgetUsing m cuts.length width 7 :=
  buildUsing_paid A w coords StoredCorridorCutMask.read cuts factor Bpos factorFits (fun _ _ => le_rfl) fit


theorem buildMasksWord_length {n m : Nat} (A : Adjacency n) (w : Weights n) (coords : Fin m → Edge n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (word : BinaryArithmetic.Bits) :
    (buildMasksWord A w coords cuts word).1.length = m+cuts.length := by
  simp [buildMasksWord,buildStored]

theorem buildMasksWord_paid {n m width : Nat} (A : Adjacency n) (w : Weights n) (coords : Fin m → Edge n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (word : BinaryArithmetic.Bits) (positiveWidth : 1 ≤ width)
    (wordFit : word.length ≤ width)
    (fit : ∀ i, StoredBounded w[(coords i).1.val][(coords i).2.val] width) :
    (∀ row ∈ (buildMasksWord A w coords cuts word).1, row.Fits (outputWidth width)) ∧
      (buildMasksWord A w coords cuts word).2 ≤ budgetUsing m cuts.length width 7 := by
  have factorFit : StoredBounded (rawFactor word) (width+1) :=
    ⟨wordFit.trans (Nat.le_succ _),Nat.le_add_left 1 width⟩
  exact buildStored_paid A w coords StoredCorridorCutMask.read cuts (rawFactor word,0) positiveWidth
    factorFit (Nat.zero_le _) (fun _ _ => le_rfl) fit

/-- Signed field kernels for assembling one raw factor trial. -/
structure ScalarArithmetic where
  multiply : SignedFraction → SignedFraction → SignedFraction × ℕ
  difference : SignedFraction → SignedFraction → SignedFraction × ℕ
  multiplyBudget : ℕ → ℕ
  differenceBudget : ℕ → ℕ
  multiply_words : ∀ a b, (multiply a b).1 = (MeasuredSignedRational.mul a b).1
  difference_words : ∀ a b, (difference a b).1 = (MeasuredSignedRational.sub a b).1
  multiply_bounds : ∀ {a b : SignedFraction} {width : ℕ},
    StoredBounded a.fields width → StoredBounded b.fields width →
    StoredBounded (multiply a b).1.fields (3*width+2) ∧ (multiply a b).2 ≤ multiplyBudget width
  difference_bounds : ∀ {a b : SignedFraction} {width : ℕ},
    StoredBounded a.fields width → StoredBounded b.fields width →
    StoredBounded (difference a b).1.fields (3*width+2) ∧ (difference a b).2 ≤ differenceBudget width

private def entryUsing (arithmetic : ScalarArithmetic) (flag : Bool × ℕ) (scaled : SignedFraction) :
    SignedFraction × ℕ :=
  let cost := arithmetic.difference (bit flag.1) scaled
  (cost.1,flag.2+cost.2)

private def trialRowUsing {n m : ℕ} (arithmetic : ScalarArithmetic) (coordinates : Fin m → Edge n)
    (scaled : Vector SignedFraction m) (lookup : Edge n → Bool × ℕ) : Row m × ℕ :=
  let costs := Vector.ofFn fun i => entryUsing arithmetic (lookup (coordinates i)) (scaled.get i)
  (⟨costs.map Prod.fst,MeasuredSignedRational.negate one⟩,fees costs)

private theorem trialRowUsing_words {n m : ℕ} (arithmetic : ScalarArithmetic) (coordinates : Fin m → Edge n)
    (scaled : Vector SignedFraction m) (lookup reference : Edge n → Bool × ℕ)
    (words : ∀ e, (lookup e).1 = (reference e).1) :
    (trialRowUsing arithmetic coordinates scaled lookup).1 = (trialRow coordinates scaled reference).1 := by
  have columns : (trialRowUsing arithmetic coordinates scaled lookup).1.coeff =
      (trialRow coordinates scaled reference).1.coeff := by
    apply Vector.ext
    intro i valid
    simp only [trialRowUsing,trialRow,Vector.getElem_map,Vector.getElem_ofFn,entryUsing,entry,
      arithmetic.difference_words,words]
  change Row.mk _ (MeasuredSignedRational.negate one) = Row.mk _ (MeasuredSignedRational.negate one)
  exact congrArg (fun v => Row.mk v (MeasuredSignedRational.negate one)) columns

/-- Stored reads contributing to a trial's charged field assembly. -/
structure Access {n : ℕ} (A : Adjacency n) (w : Weights n) where
  weight : Edge n → Fraction × ℕ
  flag : StoredCorridorCutMask.Mask n → Edge n → Bool × ℕ
  weightBudget : ℕ
  flagBudget : ℕ
  weight_words : ∀ e, (weight e).1 = MeasuredUnitBudgetPreparation.arcFraction A w e
  flag_words : ∀ mask e, (flag mask e).1 = (StoredCorridorCutMask.read mask e).1
  weight_paid : ∀ e, (weight e).2 ≤ weightBudget
  flag_paid : ∀ mask e, (flag mask e).2 ≤ flagBudget

def recordedAccess {n : ℕ} (A : Adjacency n) (w : Weights n) : Access A w where
  weight := fun e => (MeasuredUnitBudgetPreparation.arcFraction A w e,0)
  flag := StoredCorridorCutMask.read
  weightBudget := 0
  flagBudget := 7
  weight_words := fun _ => rfl
  flag_words := fun _ _ => rfl
  weight_paid := fun _ => Nat.le_refl _
  flag_paid := fun _ _ => Nat.le_refl _

private def scaledWeightsUsing {n m : ℕ} (arithmetic : ScalarArithmetic) {A : Adjacency n} {w : Weights n}
    (access : Access A w)
    (coordinates : Fin m → Edge n) (factor : SignedFraction) : Vector (SignedFraction × ℕ) m :=
  Vector.ofFn fun i =>
    let loaded := access.weight (coordinates i)
    let scaled := arithmetic.multiply factor (positive loaded.1)
    (scaled.1,scaled.2+loaded.2)

private theorem scaledWeightsUsing_words {n m : ℕ} (arithmetic : ScalarArithmetic) {A : Adjacency n} {w : Weights n}
    (access : Access A w)
    (coordinates : Fin m → Edge n) (factor : SignedFraction) :
    (scaledWeightsUsing arithmetic access coordinates factor).map Prod.fst =
      (scaledWeights A w coordinates factor).map Prod.fst := by
  apply Vector.ext
  intro i valid
  simp only [scaledWeightsUsing,scaledWeights,Vector.getElem_map,Vector.getElem_ofFn,access.weight_words,arithmetic.multiply_words]

def buildMasksWordWithAccess {n m : ℕ} (arithmetic : ScalarArithmetic) {A : Adjacency n} {w : Weights n}
    (access : Access A w)
    (coordinates : Fin m → Edge n) (cuts : List (StoredCorridorCutMask.Mask n)) (word : BinaryArithmetic.Bits) :
    List (Row m) × ℕ :=
  let scaled := scaledWeightsUsing arithmetic access coordinates (positive (rawFactor word))
  let violated := cuts.map (fun cut => trialRowUsing arithmetic coordinates (scaled.map Prod.fst) (access.flag cut))
  ((List.finRange m).map nonnegative ++ violated.map Prod.fst,fees scaled+(violated.map Prod.snd).sum)

theorem buildMasksWordWithAccess_words {n m : ℕ} (arithmetic : ScalarArithmetic) {A : Adjacency n} {w : Weights n}
    (access : Access A w)
    (coordinates : Fin m → Edge n) (cuts : List (StoredCorridorCutMask.Mask n)) (word : BinaryArithmetic.Bits) :
    (buildMasksWordWithAccess arithmetic access coordinates cuts word).1 = (buildMasksWord A w coordinates cuts word).1 := by
  simp only [buildMasksWordWithAccess,buildMasksWord,buildStored,scaledWeightsUsing_words,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro mask _
  exact trialRowUsing_words arithmetic coordinates _ (access.flag mask) (StoredCorridorCutMask.read mask) (access.flag_words mask)

def buildMasksWordWithAccessBudget (arithmetic : ScalarArithmetic) (m cuts width weightFee flagFee : ℕ) : ℕ :=
  m*(arithmetic.multiplyBudget (width+1)+weightFee)+cuts*(m*(flagFee+arithmetic.differenceBudget (3*(width+1)+2)))

private theorem trialRowUsing_paid {n m width : ℕ} (arithmetic : ScalarArithmetic) {A : Adjacency n} {w : Weights n}
    (access : Access A w)
    (coords : Fin m → Edge n) (scaled : Vector SignedFraction m) (mask : StoredCorridorCutMask.Mask n)
    (positive : 1 ≤ width) (fit : ∀ i, StoredBounded (scaled.get i).fields width) :
    (trialRowUsing arithmetic coords scaled (access.flag mask)).2 ≤
      m*(access.flagBudget+arithmetic.differenceBudget width) := by
  let cell := fun i => entryUsing arithmetic (access.flag mask (coords i)) (scaled.get i)
  have bound (i : Fin m) := (arithmetic.difference_bounds
    (bit_width (access.flag mask (coords i)).1 positive) (fit i)).2
  exact fees_paid cell (fun i => Nat.add_le_add (access.flag_paid mask (coords i)) (bound i))

theorem buildMasksWordWithAccess_paid {n m width : ℕ} (arithmetic : ScalarArithmetic)
    {A : Adjacency n} {w : Weights n} (access : Access A w) (coords : Fin m → Edge n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (word : BinaryArithmetic.Bits) (positive : 1 ≤ width)
    (wordFit : word.length ≤ width)
    (fit : ∀ i, StoredBounded w[(coords i).1.val][(coords i).2.val] width) :
    (∀ row ∈ (buildMasksWordWithAccess arithmetic access coords cuts word).1, row.Fits (outputWidth width)) ∧
      (buildMasksWordWithAccess arithmetic access coords cuts word).2 ≤
        buildMasksWordWithAccessBudget arithmetic m cuts.length width access.weightBudget access.flagBudget := by
  let scaled := scaledWeightsUsing arithmetic access coords (MeasuredFallbackTrialRows.positive (rawFactor word))
  let violated := cuts.map (fun cut => trialRowUsing arithmetic coords (scaled.map Prod.fst) (access.flag cut))
  have factorFit : StoredBounded (MeasuredFallbackTrialRows.positive (rawFactor word)).fields (width+1) := by
    change word.length ≤ width+1 ∧ [true].length ≤ width+1
    exact ⟨wordFit.trans (Nat.le_succ _),by simp⟩
  have loaded (i : Fin m) : StoredBounded (access.weight (coords i)).1 (width+1) := by
    rw [access.weight_words]
    exact BinaryFractionalWalkBounds.stored_mono (MeasuredUnitBudgetPreparation.arcFraction_stored A w (coords i) positive (fit i))
      (Nat.le_succ _)
  have cell (i : Fin m) := arithmetic.multiply_bounds factorFit (b := MeasuredFallbackTrialRows.positive
      (access.weight (coords i)).1) (loaded i)
  have scaledFit (i : Fin m) : StoredBounded ((scaled.map Prod.fst).get i).fields (3*(width+1)+2) := by
    simpa only [scaled,scaledWeightsUsing,mapped_get] using (cell i).1
  have sums : fees scaled ≤ m*(arithmetic.multiplyBudget (width+1)+access.weightBudget) :=
    fees_paid _ (fun i => Nat.add_le_add (cell i).2 (access.weight_paid (coords i)))
  refine ⟨?_,?_⟩
  · rw [buildMasksWordWithAccess_words]
    exact (buildMasksWord_paid A w coords cuts word positive wordFit fit).1
  · let fees := violated.map Prod.snd
    have each : ∀ fee ∈ fees, fee ≤ m*(access.flagBudget+arithmetic.differenceBudget (3*(width+1)+2)) := by
      intro fee seen
      obtain ⟨r,present,rfl⟩ := List.mem_map.mp seen
      obtain ⟨cut,_,rfl⟩ := List.mem_map.mp present
      exact trialRowUsing_paid arithmetic access coords _ cut (by omega) scaledFit
    have count : fees.length = cuts.length := by simp [fees,violated]
    have total := List.sum_le_length_nsmul fees _ each
    rw [count,nsmul_eq_mul] at total
    exact Nat.add_le_add sums total

def buildMasksWordUsing {n m : ℕ} (arithmetic : ScalarArithmetic) (A : Adjacency n) (w : Weights n)
    (coordinates : Fin m → Edge n) (cuts : List (StoredCorridorCutMask.Mask n)) (word : BinaryArithmetic.Bits) :
    List (Row m) × ℕ :=
  buildMasksWordWithAccess arithmetic (recordedAccess A w) coordinates cuts word

theorem buildMasksWordUsing_words {n m : ℕ} (arithmetic : ScalarArithmetic) (A : Adjacency n) (w : Weights n)
    (coordinates : Fin m → Edge n) (cuts : List (StoredCorridorCutMask.Mask n)) (word : BinaryArithmetic.Bits) :
    (buildMasksWordUsing arithmetic A w coordinates cuts word).1 = (buildMasksWord A w coordinates cuts word).1 :=
  buildMasksWordWithAccess_words arithmetic (recordedAccess A w) coordinates cuts word

def buildMasksWordUsingBudget (arithmetic : ScalarArithmetic) (m cuts width : ℕ) : ℕ :=
  buildMasksWordWithAccessBudget arithmetic m cuts width 0 7

theorem buildMasksWordUsing_paid {n m width : ℕ} (arithmetic : ScalarArithmetic)
    (A : Adjacency n) (w : Weights n) (coords : Fin m → Edge n)
    (cuts : List (StoredCorridorCutMask.Mask n)) (word : BinaryArithmetic.Bits) (positive : 1 ≤ width)
    (wordFit : word.length ≤ width)
    (fit : ∀ i, StoredBounded w[(coords i).1.val][(coords i).2.val] width) :
    (∀ row ∈ (buildMasksWordUsing arithmetic A w coords cuts word).1, row.Fits (outputWidth width)) ∧
      (buildMasksWordUsing arithmetic A w coords cuts word).2 ≤ buildMasksWordUsingBudget arithmetic m cuts.length width :=
  buildMasksWordWithAccess_paid arithmetic (recordedAccess A w) coords cuts word positive wordFit fit

end DirectedFlowCutGap.MeasuredFallbackTrialRows
