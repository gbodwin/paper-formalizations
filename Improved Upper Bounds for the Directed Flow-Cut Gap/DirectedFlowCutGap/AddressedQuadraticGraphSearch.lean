import DirectedFlowCutGap.AddressedReflexiveCorridor
import DirectedFlowCutGap.CheckedQuotaMass
import DirectedFlowCutGap.DirectNaturalView

/-! Evaluate the optimized positive-support guard from the graph and the
supplied factor and multiplier. The ledger includes the original total
and every reached binary admissibility test. -/
namespace DirectedFlowCutGap.AddressedQuadraticGraphSearch

open scoped NNRat
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge arcSet)

private theorem nonzero_value (word : Bits) : (! (BinaryArithmetic.isZero word).1) = true ↔ 0 < value word := by
  rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,(BinaryArithmetic.isZero_spec word).1,Nat.pos_iff_ne_zero]

private def controls (vertices factor multiplier : Bits) : Bool × ℕ :=
  let dimension := BinaryArithmetic.lessEqual [false,true] vertices
  let a := BinaryArithmetic.isZero factor
  let m := BinaryArithmetic.isZero multiplier
  (dimension.1 && !a.1 && !m.1,dimension.2+a.2+m.2+4)

private theorem controls_value (vertices factor multiplier : Bits) :
    (controls vertices factor multiplier).1 = true ↔
      2 ≤ value vertices ∧ 0 < value factor ∧ 0 < value multiplier := by
  simp only [controls,Bool.and_eq_true,nonzero_value,(BinaryArithmetic.lessEqual_spec _ _).1,
    and_assoc]
  rfl

private def threshold (total : Fraction) (factor multiplier : Bits) : Bool × ℕ :=
  let unit := BinaryRational.le BinaryRational.one total
  if unit.1 then
    let span := AddressedOptimalSpan.compute total factor multiplier
    let empty := BinaryArithmetic.isZero span.1
    (!empty.1,unit.2+span.2+empty.2+5)
  else (false,unit.2+4)

private theorem threshold_value (total : Fraction) (factor multiplier : Bits) :
    (threshold total factor multiplier).1 = true ↔
      1 ≤ (decode total).value ∧
        0 < RationalOptimalPositiveSupport.spanBound (decode total).value (value factor) (value multiplier) := by
  have unit : (BinaryRational.le BinaryRational.one total).1 = true ↔ 1 ≤ (decode total).value := by
    simp only [BinaryRational.le_decode,BinaryRational.decode_one,RawNonnegativeRational.Code.le_eq_true,
      RawNonnegativeRational.Code.value_one]
  unfold threshold
  dsimp only
  split
  · rename_i allowed
    simp only [nonzero_value,AddressedOptimalSpan.compute_value,unit.mp allowed,true_and]
  · rename_i refused
    simp [show ¬ 1 ≤ (decode total).value from fun h => refused (unit.mpr h)]

private abbrev Search (n : ℕ) :=
  Adjacency n → Weights n → Bits → Fraction → Bits → Bits → Bool × ℕ

private def runWith {n width : ℕ} (search : Search n) (A : Adjacency n) (w : Weights n)
    (factor multiplier : Bits) (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) : Bool × ℕ :=
  let vertices := DirectNaturalView.encode n
  let basic := controls vertices.1 factor multiplier
  if basic.1 then
    let total := CheckedQuotaMass.run A w (fun e => fits e.1 e.2)
    let allowed := threshold total.1 factor multiplier
    if allowed.1 then
      let found := search A w vertices.1 total.1 factor multiplier
      (found.1,vertices.2+basic.2+total.2+allowed.2+found.2+6)
    else (false,vertices.2+basic.2+total.2+allowed.2+5)
  else (false,vertices.2+basic.2+4)

def run {n width : ℕ} (A : Adjacency n) (w : Weights n) (factor multiplier : Bits)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) : Bool × ℕ :=
  runWith AddressedQuadraticCorridor.search A w factor multiplier fits

def runReflexive {n width : ℕ} (A : Adjacency n) (w : Weights n) (factor multiplier : Bits)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) : Bool × ℕ :=
  runWith AddressedReflexiveCorridor.searchRows A w factor multiplier fits

theorem runReflexive_value {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (factor multiplier : Bits) (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width)
    (dimension : n.size ≤ width) :
    (runReflexive A w factor multiplier fits).1 = (run A w factor multiplier fits).1 := by
  let vertices := DirectNaturalView.encode n
  let total := CheckedQuotaMass.run A w (fun e => fits e.1 e.2)
  have same := AddressedReflexiveCorridor.searchRows_refines A w vertices.1 total.1 factor multiplier
    dimension fits
  change (if (controls vertices.1 factor multiplier).1 then
    if (threshold total.1 factor multiplier).1 then (_,_) else (false,_) else (false,_) : Bool × ℕ).1 =
    (if (controls vertices.1 factor multiplier).1 then
    if (threshold total.1 factor multiplier).1 then (_,_) else (false,_) else (false,_) : Bool × ℕ).1
  by_cases basic : (controls vertices.1 factor multiplier).1 = true
  · by_cases allowed : (threshold total.1 factor multiplier).1 = true
    · simp only [ite_eq_left basic,ite_eq_left allowed]
      exact same
    · simp only [ite_eq_left basic,ite_eq_right allowed]
  · simp only [ite_eq_right basic]

theorem run_refines {n width : ℕ} (A : Adjacency n) (w : Weights n) (factor multiplier : Bits)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) (dimension : n.size ≤ width) :
    (run A w factor multiplier fits).1 = RationalOptimalPositiveSupport.check A w (value factor) (value multiplier) := by
  let vertices := DirectNaturalView.encode n
  let total := CheckedQuotaMass.run A w (fun e => fits e.1 e.2)
  have verticesExact : value vertices.1 = n := by
    change value (DirectNaturalView.encode n).1 = n
    rw [DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have totalExact : (decode total.1).value = originalTotal A w :=
    (CheckedQuotaMass.run_spec A w (fun e => fits e.1 e.2) dimension).1
  have first := controls_value vertices.1 factor multiplier
  have second := threshold_value total.1 factor multiplier
  rw [verticesExact] at first
  rw [totalExact] at second
  change (if (controls vertices.1 factor multiplier).1 then
    if (threshold total.1 factor multiplier).1 then _ else _ else _ : Bool × ℕ).1 = _
  by_cases basic : (controls vertices.1 factor multiplier).1 = true
  · obtain ⟨enough,aPos,mPos⟩ := first.mp basic
    rw [ite_eq_left basic]
    by_cases allowed : (threshold total.1 factor multiplier).1 = true
    · obtain ⟨unit,spanPos⟩ := second.mp allowed
      rw [ite_eq_left allowed]
      change (AddressedQuadraticCorridor.search A w vertices.1 total.1 factor multiplier).1 = _
      unfold AddressedQuadraticCorridor.search
      dsimp only
      rw [AddressedQuadraticCorridor.build_refines A w factor dimension fits]
      rw [AddressedTunableSupportSearch.search_refines _ _ _ _ _ _ verticesExact aPos mPos,
        AddressedOptimalPositiveSupport.search_refines,totalExact]
      simp [RationalOptimalPositiveSupport.check,enough,aPos,mPos,unit,spanPos]
    · rw [ite_eq_right allowed]
      have absent : ¬ (1 ≤ originalTotal A w ∧
          0 < RationalOptimalPositiveSupport.spanBound (originalTotal A w) (value factor) (value multiplier)) :=
        fun h => allowed (second.mpr h)
      simp only [RationalOptimalPositiveSupport.check]
      have flags : ¬ (2 ≤ n ∧ 0 < value factor ∧ 0 < value multiplier ∧
          0 < RationalOptimalPositiveSupport.spanBound (originalTotal A w) (value factor) (value multiplier) ∧
          1 ≤ originalTotal A w) := fun h => absent ⟨h.2.2.2.2,h.2.2.2.1⟩
      simp [flags]
  · rw [ite_eq_right basic]
    have flags : ¬ (2 ≤ n ∧ 0 < value factor ∧ 0 < value multiplier ∧
        0 < RationalOptimalPositiveSupport.spanBound (originalTotal A w) (value factor) (value multiplier) ∧
        1 ≤ originalTotal A w) := fun h => basic (first.mpr ⟨h.1,h.2.1,h.2.2.1⟩)
    simp [RationalOptimalPositiveSupport.check,flags]

theorem admits_clipped {n width : ℕ} (A : Adjacency n) (w : Weights n) (factor multiplier : Bits)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) (dimension : n.size ≤ width)
    (accepted : (run A w factor multiplier fits).1 = true) :
    RationalQuadraticCorridorGuard.clippedGuard A w (value factor) (value multiplier) = true := by
  rw [run_refines A w factor multiplier fits dimension] at accepted
  exact RationalOptimalPositiveSupport.guard_of_check A w _ _ accepted

private def controlsBudget (width : ℕ) : ℕ :=
  17*(max 2 width+1)+8*(width+1)+4

private theorem controls_paid {width : ℕ} (vertices factor multiplier : Bits)
    (verticesFit : vertices.length ≤ width) (factorFit : factor.length ≤ width)
    (multiplierFit : multiplier.length ≤ width) :
    (controls vertices factor multiplier).2 ≤ controlsBudget width := by
  have compared := (BinaryArithmetic.lessEqual_spec [false,true] vertices).2
  have bound : max ([false,true] : Bits).length vertices.length ≤ max 2 width :=
    max_le_max (by decide) verticesFit
  have a := (BinaryArithmetic.isZero_spec factor).2
  have m := (BinaryArithmetic.isZero_spec multiplier).2
  simp only [controls,controlsBudget] at *
  omega

private def thresholdBudget (width : ℕ) : ℕ :=
  2048*(width+1)^2 + AddressedOptimalSpan.budget width +
    4*(AddressedOptimalSpan.width width+1)+5

private theorem threshold_paid {width : ℕ} (total : Fraction) (factor multiplier : Bits)
    (unit : 1 ≤ width) (totalFit : StoredBounded total width)
    (factorFit : factor.length ≤ width) (multiplierFit : multiplier.length ≤ width) :
    (threshold total factor multiplier).2 ≤ thresholdBudget width := by
  have one : StoredBounded BinaryRational.one width := by
    simpa only [StoredBounded,BinaryRational.one,List.length_cons,List.length_nil,zero_add,
      and_self] using unit
  have compared := BinaryRational.le_charge one totalFit
  obtain ⟨spanFit,spanPaid⟩ := AddressedOptimalSpan.compute_bounds total factor multiplier
    totalFit factorFit multiplierFit
  have zeroPaid := (BinaryArithmetic.isZero_spec (AddressedOptimalSpan.compute total factor multiplier).1).2
  unfold threshold thresholdBudget
  dsimp only
  split <;> dsimp only <;> omega

private def checkWidth (n width : ℕ) : ℕ := max width (n*n*(width+1)+1)

private def budgetWith (searchBudget : ℕ → ℕ → ℕ) (n arcs width : ℕ) : ℕ :=
  16*(width+1)^2 + controlsBudget width + CheckedQuotaMass.budget n arcs width +
    thresholdBudget (checkWidth n width) + searchBudget n (checkWidth n width)+6

def budget (n arcs width : ℕ) : ℕ :=
  budgetWith AddressedQuadraticCorridor.searchBudget n arcs width

def reflexiveBudget (n arcs width : ℕ) : ℕ :=
  budgetWith AddressedReflexiveCorridor.searchRowsBudget n arcs width

private theorem runWith_paid {n width : ℕ} (search : Search n) (searchBudget : ℕ → ℕ → ℕ)
    (search_paid : ∀ {searchWidth : ℕ} (A : Adjacency n) (w : Weights n)
      (vertices : Bits) (total : Fraction) (factor multiplier : Bits),
      n.size ≤ searchWidth → vertices.length ≤ searchWidth →
      (∀ s t : Fin n, StoredBounded w[s.val][t.val] searchWidth) → StoredBounded total searchWidth →
      factor.length ≤ searchWidth → multiplier.length ≤ searchWidth →
      (search A w vertices total factor multiplier).2 ≤ searchBudget n searchWidth)
    (A : Adjacency n) (w : Weights n) (factor multiplier : Bits)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) (dimension : n.size ≤ width)
    (factorFit : factor.length ≤ width) (multiplierFit : multiplier.length ≤ width) :
    (runWith search A w factor multiplier fits).2 ≤ budgetWith searchBudget n (arcSet A).card width := by
  let vertices := DirectNaturalView.encode n
  let total := CheckedQuotaMass.run A w (fun e => fits e.1 e.2)
  let basic := controls vertices.1 factor multiplier
  let allowed := threshold total.1 factor multiplier
  let found := search A w vertices.1 total.1 factor multiplier
  let B := checkWidth n width
  have wider : width ≤ B := le_max_left _ _
  have unit : 1 ≤ B := (Nat.le_add_left 1 _).trans (le_max_right _ _)
  have verticesFit : vertices.1.length ≤ width := by
    change n.bits.length ≤ width
    rwa [Nat.size_eq_bits_len]
  have verticesPaid : vertices.2 ≤ 16*(width+1)^2 := by
    change (DirectNaturalView.encode n).2 ≤ _
    rw [DirectNaturalView.encode_eq]
    exact (BinaryNaturalView.encode_paid n).trans (by gcongr)
  obtain ⟨_,massFit,massPaid⟩ := CheckedQuotaMass.run_spec A w (fun e => fits e.1 e.2) dimension
  have totalFit : StoredBounded total.1 B :=
    BinaryFractionalWalkBounds.stored_mono massFit (le_max_right _ _)
  change total.2 ≤ _ at massPaid
  have basicPaid : basic.2 ≤ controlsBudget width :=
    controls_paid vertices.1 factor multiplier verticesFit factorFit multiplierFit
  have allowedPaid : allowed.2 ≤ thresholdBudget B :=
    threshold_paid total.1 factor multiplier unit totalFit (factorFit.trans wider) (multiplierFit.trans wider)
  have searchPaid : found.2 ≤ searchBudget n B :=
    search_paid A w vertices.1 total.1 factor multiplier
      (dimension.trans wider) (verticesFit.trans wider)
      (fun s t => BinaryFractionalWalkBounds.stored_mono (fits s t) wider) totalFit
      (factorFit.trans wider) (multiplierFit.trans wider)
  change (if basic.1 then
    if allowed.1 then (found.1,vertices.2+basic.2+total.2+allowed.2+found.2+6)
      else (false,vertices.2+basic.2+total.2+allowed.2+5)
    else (false,vertices.2+basic.2+4)).2 ≤ _
  change _ ≤ 16*(width+1)^2 + controlsBudget width + CheckedQuotaMass.budget n (arcSet A).card width +
    thresholdBudget B + searchBudget n B+6
  split
  · split <;> dsimp only <;> omega
  · dsimp only
    omega

theorem run_paid {n width : ℕ} (A : Adjacency n) (w : Weights n) (factor multiplier : Bits)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) (dimension : n.size ≤ width)
    (factorFit : factor.length ≤ width) (multiplierFit : multiplier.length ≤ width) :
    (run A w factor multiplier fits).2 ≤ budget n (arcSet A).card width :=
  runWith_paid AddressedQuadraticCorridor.search AddressedQuadraticCorridor.searchBudget
    AddressedQuadraticCorridor.search_paid A w factor multiplier fits dimension factorFit multiplierFit

theorem runReflexive_paid {n width : ℕ} (A : Adjacency n) (w : Weights n) (factor multiplier : Bits)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) (dimension : n.size ≤ width)
    (factorFit : factor.length ≤ width) (multiplierFit : multiplier.length ≤ width) :
    (runReflexive A w factor multiplier fits).2 ≤ reflexiveBudget n (arcSet A).card width :=
  runWith_paid AddressedReflexiveCorridor.searchRows AddressedReflexiveCorridor.searchRowsBudget
    AddressedReflexiveCorridor.searchRows_paid A w factor multiplier fits dimension factorFit multiplierFit

end DirectedFlowCutGap.AddressedQuadraticGraphSearch
