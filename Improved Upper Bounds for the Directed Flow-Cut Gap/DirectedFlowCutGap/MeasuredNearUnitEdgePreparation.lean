import DirectedFlowCutGap.MeasuredUnitBudgetPreparation
import DirectedFlowCutGap.RationalNearUnitEdgeFamily

/-! Binary preparation for the near-unit quota family. The budget test uses
the literal numerator and denominator, and reports the work on rejection. -/
namespace DirectedFlowCutGap.MeasuredNearUnitEdgePreparation

open scoped NNRat
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction StoredBounded decode)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalTotal originalWeight)
open RationalNearUnitEdgeFamily (NearBudget doubledFields)
open MeasuredUnitBudgetPreparation (arcFraction arcMass arcMass_value arcMass_bounds
  emptyCheck emptyCheck_value emptyCheck_paid)

private def rational (a : Fraction) : ℚ≥0 := (decode a).value

private def natural (bits : Bits) : Fraction := ⟨bits,[true],by decide⟩

private def half : Fraction := ⟨[true],[false,true],by decide⟩

private theorem natural_value (bits : Bits) : rational (natural bits) = (value bits : ℚ≥0) := by
  simp [rational,natural,decode,RawNonnegativeRational.Code.value,value]

private theorem half_value : rational half = 1/2 := by
  norm_num [rational,half,decode,RawNonnegativeRational.Code.value,value]

private theorem one_value : rational BinaryRational.one = 1 := by simp [rational]

private theorem le_value (a b : Fraction) :
    (BinaryRational.le a b).1 = true ↔ rational a ≤ rational b := by
  simp only [BinaryRational.le_decode,RawNonnegativeRational.Code.le_eq_true,rational]

private theorem add_value (a b : Fraction) :
    rational (BinaryRational.add a b).1 = rational a + rational b := by simp [rational]

private theorem mul_value (a b : Fraction) :
    rational (BinaryRational.mul a b).1 = rational a * rational b := by simp [rational]

def check (vertices : Bits) (mass : Fraction) : Bool × ℕ :=
  let n := natural vertices
  let cap := BinaryRational.add n half
  let weighted := BinaryRational.mul n mass
  let lower := BinaryRational.le BinaryRational.one mass
  let upper := BinaryRational.le weighted.1 cap.1
  (lower.1 && upper.1,cap.2+weighted.2+lower.2+upper.2+8)

theorem check_value (vertices : Bits) (mass : Fraction) :
    (check vertices mass).1 = true ↔ NearBudget (value vertices) (decode mass).value := by
  unfold NearBudget check
  simp only [Bool.and_eq_true,le_value,add_value,mul_value,natural_value,half_value,one_value]
  change (_ ∧ _ ≤ _) ↔ 1 ≤ rational mass ∧ _
  let n : ℚ≥0 := (value vertices : ℚ≥0)
  have split (lower : 1 ≤ rational mass) : n * rational mass = n + n * (rational mass-1) := by
    calc
      _ = n * ((rational mass-1)+1) := congrArg (n * ·) (tsub_add_cancel_of_le lower).symm
      _ = _ := by ring
  constructor
  · rintro ⟨lower,within⟩
    refine ⟨lower,?_⟩
    change n * rational mass ≤ n+1/2 at within
    rw [split lower] at within
    exact (add_le_add_iff_left n).mp within
  · rintro ⟨lower,within⟩
    refine ⟨lower,?_⟩
    change n * rational mass ≤ n+1/2
    rw [split lower]
    exact (add_le_add_iff_left n).mpr within

def checkBudget (width : ℕ) : ℕ := 8192*(2*width+4)^2+8

theorem check_paid (vertices : Bits) (mass : Fraction) {width : ℕ} (two : 2 ≤ width)
    (size : vertices.length ≤ width) (fit : StoredBounded mass width) :
    (check vertices mass).2 ≤ checkBudget width := by
  let W := 2*width+3
  let n := natural vertices
  have nFit : StoredBounded n width := ⟨size,by change 1 ≤ width; omega⟩
  have hFit : StoredBounded half width := ⟨by change 1 ≤ width; omega,two⟩
  have oFit : StoredBounded BinaryRational.one width :=
    ⟨by change 1 ≤ width; omega,by change 1 ≤ width; omega⟩
  have enlarge {x : Fraction} (known : StoredBounded x width) : StoredBounded x W :=
    BinaryFractionalWalkBounds.stored_mono known (by unfold W; omega)
  have cap : StoredBounded (BinaryRational.add n half).1 W := by
    have stored := BinaryRational.add_stored_bounded (BinaryFractionalRows.stored_raw_bound nFit)
      (BinaryFractionalRows.stored_raw_bound hFit)
    exact BinaryFractionalWalkBounds.stored_mono stored (by unfold W; omega)
  have weighted : StoredBounded (BinaryRational.mul n mass).1 W := by
    have stored := BinaryRational.mul_stored_bounded (BinaryFractionalRows.stored_raw_bound nFit)
      (BinaryFractionalRows.stored_raw_bound fit)
    exact BinaryFractionalWalkBounds.stored_mono stored (by unfold W; omega)
  have a := BinaryRational.add_charge (enlarge nFit) (enlarge hFit)
  have b := BinaryRational.mul_charge (enlarge nFit) (enlarge fit)
  have c := BinaryRational.le_charge (enlarge oFit) (enlarge fit)
  have d := BinaryRational.le_charge weighted cap
  change (BinaryRational.add n half).2+(BinaryRational.mul n mass).2+
    (BinaryRational.le BinaryRational.one mass).2+
    (BinaryRational.le (BinaryRational.mul n mass).1 (BinaryRational.add n half).1).2+8 ≤ _
  unfold checkBudget
  change _ ≤ 8192*(W+1)^2+8
  omega

/-- Keep and double only lengths strictly above the original surplus. -/
private def field {n : ℕ} (A : Adjacency n) (w : Weights n) (mass : Fraction) (e : Edge n) :
    Fraction × ℕ :=
  let threshold := BinaryRational.add BinaryRational.one (arcFraction A w e)
  let outside := BinaryRational.le threshold.1 mass
  if outside.1 then (BinaryRational.zero,threshold.2+outside.2+7)
  else
    let doubled := BinaryRational.add w[e.1.val][e.2.val] w[e.1.val][e.2.val]
    (doubled.1,threshold.2+outside.2+doubled.2+11)

private theorem field_value {n : ℕ} (A : Adjacency n) (w : Weights n) (mass : Fraction) (e : Edge n)
    (total : rational mass = originalTotal A w) :
    (field A w mass e).1 = (doubledFields A w)[e.1.val][e.2.val] := by
  have leave : (BinaryRational.le (BinaryRational.add BinaryRational.one (arcFraction A w e)).1 mass).1 = true ↔
      1+originalWeight A w e ≤ originalTotal A w := by
    rw [le_value,add_value,one_value,total]
    simp only [rational,MeasuredUnitBudgetPreparation.arcFraction_value]
  obtain ⟨s,t⟩ := e
  unfold field doubledFields
  simp only [Vector.getElem_ofFn,Fin.eta]
  by_cases chosen : originalTotal A w < 1+originalWeight A w (s,t)
  · rw [ite_eq_right (fun omitted => not_le_of_gt chosen (leave.mp omitted)),ite_eq_left chosen]
  · rw [ite_eq_left (leave.mpr (le_of_not_gt chosen)),ite_eq_right chosen]

private def fieldBudget (width totalWidth : ℕ) : ℕ := 6144*(2*width+totalWidth+4)^2+11

private theorem field_bounds {n width totalWidth : ℕ} (A : Adjacency n) (w : Weights n)
    (mass : Fraction) (e : Edge n) (one : 1 ≤ width) (fit : StoredBounded w[e.1.val][e.2.val] width)
    (massFit : StoredBounded mass totalWidth) :
    StoredBounded (field A w mass e).1 (2*width+2) ∧
      (field A w mass e).2 ≤ fieldBudget width totalWidth := by
  let B := 2 * width + totalWidth + 3
  let arc := arcFraction A w e
  let x := w[e.1.val][e.2.val]
  have ofFit : StoredBounded BinaryRational.one width := ⟨one,one⟩
  have xFit : StoredBounded x width := fit
  have arcFit : StoredBounded arc width := MeasuredUnitBudgetPreparation.arcFraction_stored A w e one fit
  have enlarge {f : Fraction} (fits : StoredBounded f width) : StoredBounded f B :=
    BinaryFractionalWalkBounds.stored_mono fits (by unfold B; omega)
  have thresholdFit := BinaryRational.add_stored_bounded (BinaryFractionalRows.stored_raw_bound ofFit)
    (BinaryFractionalRows.stored_raw_bound arcFit)
  have compareWidth : StoredBounded (BinaryRational.add BinaryRational.one arc).1 B :=
    BinaryFractionalWalkBounds.stored_mono thresholdFit (by unfold B; omega)
  have a := BinaryRational.add_charge (enlarge ofFit) (enlarge arcFit)
  have b := BinaryRational.le_charge compareWidth (BinaryFractionalWalkBounds.stored_mono massFit (show totalWidth ≤ B by unfold B; omega))
  have c := BinaryRational.add_charge (enlarge xFit) (enlarge xFit)
  have doubledFit : StoredBounded (BinaryRational.add x x).1 (2*width+2) := by
    simpa only [Nat.two_mul] using BinaryRational.add_stored_bounded
      (BinaryFractionalRows.stored_raw_bound xFit) (BinaryFractionalRows.stored_raw_bound xFit)
  have zeroFit : StoredBounded BinaryRational.zero (2*width+2) :=
    BinaryFractionalWalkBounds.stored_mono BinaryFractionalWalkBounds.zero_stored (by omega)
  unfold field fieldBudget
  dsimp only
  split
  · refine ⟨zeroFit,?_⟩
    change (BinaryRational.add BinaryRational.one arc).2+
      (BinaryRational.le (BinaryRational.add BinaryRational.one arc).1 mass).2+7 ≤ 6144*(B+1)^2+11
    omega
  · refine ⟨doubledFit,?_⟩
    change (BinaryRational.add BinaryRational.one arc).2+
      (BinaryRational.le (BinaryRational.add BinaryRational.one arc).1 mass).2+
      (BinaryRational.add x x).2+11 ≤ 6144*(B+1)^2+11
    omega

private def fieldTable {n : ℕ} (A : Adjacency n) (w : Weights n) (mass : Fraction) :
    Vector (Vector (Fraction × ℕ) n) n :=
  Vector.ofFn fun u => Vector.ofFn fun v => field A w mass (u,v)

private def layoutWork (n : ℕ) : ℕ := 24*n*n+16*n+16

def doubled {n : ℕ} (A : Adjacency n) (w : Weights n) (mass : Fraction) : Weights n × ℕ :=
  let cells := fieldTable A w mass
  let fees := (RetainedTapeInput.allPairs n).map fun e => cells[e.1.val][e.2.val].2
  (Vector.ofFn fun u => Vector.ofFn fun v => cells[u.val][v.val].1,fees.sum+layoutWork n)

def doubledBudget (n width totalWidth : ℕ) : ℕ := n*n*fieldBudget width totalWidth+layoutWork n

theorem doubled_value {n : ℕ} (A : Adjacency n) (w : Weights n) (mass : Fraction)
    (total : (decode mass).value = originalTotal A w) : (doubled A w mass).1 = doubledFields A w := by
  ext u hu v hv
  simp only [doubled,fieldTable,Vector.getElem_ofFn,Fin.eta]
  exact field_value A w mass (⟨u,hu⟩,⟨v,hv⟩) total

theorem doubled_bounds {n width totalWidth : ℕ} (A : Adjacency n) (w : Weights n)
    (mass : Fraction) (one : 1 ≤ width) (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width)
    (massFit : StoredBounded mass totalWidth) :
    (∀ e : Edge n, StoredBounded (doubled A w mass).1[e.1.val][e.2.val] (2*width+2)) ∧
      (doubled A w mass).2 ≤ doubledBudget n width totalWidth := by
  have row (e : Edge n) := field_bounds A w mass e one (fit e) massFit
  refine ⟨fun e => by simpa only [doubled,fieldTable,Vector.getElem_ofFn,Fin.eta] using (row e).1,?_⟩
  unfold doubled doubledBudget
  simp only [fieldTable,Vector.getElem_ofFn,Fin.eta]
  let fees := (RetainedTapeInput.allPairs n).map fun e => (field A w mass e).2
  have each (p : ℕ) (member : p ∈ fees) : p ≤ fieldBudget width totalWidth := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    exact (row e).2
  have count : fees.length = n*n := by simp [fees,RetainedTapeInput.allPairs]
  have sum := List.sum_le_length_nsmul fees _ each
  rw [count,nsmul_eq_mul] at sum
  exact Nat.add_le_add_right sum _

/-- Compute exactly the ordered near-unit family, with a measured fee for
the path actually taken when its budget or empty-cut test decides. -/
def prepare {n : ℕ} (A : Adjacency n) (w : Weights n) : Option (List (Finset (Edge n))) × ℕ :=
  if 0 < n then
    let vertices := DirectNaturalView.encode n
    let total := arcMass A w
    let guard := check vertices.1 total.1
    let initial := vertices.2+total.2+guard.2+layoutWork n
    if guard.1 then
      let clear := emptyCheck A w
      if clear.1 then (some [∅],initial+clear.2+8)
      else
        let fields := doubled A w total.1
        let family := MeasuredUnitBudgetFamily.build vertices.1 A fields.1
        (some family.1,initial+clear.2+fields.2+family.2+12)
    else (none,initial+4)
  else (none,4)

private def massWidth (n width : ℕ) : ℕ := n*n*(width+1)+1

private def guardWidth (n width : ℕ) : ℕ := massWidth n width+width+2

def budget (n width : ℕ) : ℕ :=
  16*(width+1)^2+BinaryFractionalRows.sumBound (n*n) width+checkBudget (guardWidth n width)+layoutWork n+
    ChargedThresholdPreservation.budget n width 1+doubledBudget n width (massWidth n width)+
    MeasuredUnitBudgetFamily.scanBudget (2*width+2) (n*n) (4*n+2)+12

theorem prepare_spec {n width : ℕ} (A : Adjacency n) (w : Weights n)
    (one : 1 ≤ width) (size : n.size ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (prepare A w).1 = (if 0 < n ∧ NearBudget n (originalTotal A w) then
      some (RationalNearUnitEdgeFamily.cuts A w) else none) ∧
      (prepare A w).2 ≤ budget n width := by
  let vertices := DirectNaturalView.encode n
  let total := arcMass A w
  have numeric : value vertices.1 = n := by
    simp only [vertices,DirectNaturalView.encode_eq,BinaryNaturalView.encode_value]
  have sized : vertices.1.length ≤ width := by
    simpa only [vertices,DirectNaturalView.encode_eq,BinaryNaturalView.encode_bits,← Nat.size_eq_bits_len] using size
  have encoded : vertices.2 ≤ 16*(width+1)^2 := by
    have paid := BinaryNaturalView.encode_paid n
    rw [← DirectNaturalView.encode_eq] at paid
    exact paid.trans (by gcongr)
  obtain ⟨totalFit,totalPaid⟩ := arcMass_bounds A w one fit
  change total.2 ≤ BinaryFractionalRows.sumBound (n*n) width at totalPaid
  have valid : (check vertices.1 total.1).1 = true ↔ NearBudget n (originalTotal A w) := by
    simpa only [numeric,total,arcMass_value] using check_value vertices.1 total.1
  have gatePaid := check_paid vertices.1 total.1 (width := guardWidth n width)
    (by unfold guardWidth; omega) (sized.trans (by unfold guardWidth; omega))
    (BinaryFractionalWalkBounds.stored_mono totalFit (show massWidth n width ≤ guardWidth n width by unfold guardWidth; omega))
  by_cases hn : 0 < n
  · by_cases near : NearBudget n (originalTotal A w)
    · have pass := valid.mpr near
      have clearPaid := emptyCheck_paid A w fit
      by_cases empty : (emptyCheck A w).1 = true
      · have old : RationalInstanceEdgeFactor.emptyCutAccepted A w = true := (emptyCheck_value A w).symm.trans empty
        unfold prepare
        dsimp only
        rw [ite_eq_left hn,ite_eq_left pass,ite_eq_left empty,ite_eq_left ⟨hn,near⟩]
        refine ⟨?_,?_⟩
        · rw [RationalNearUnitEdgeFamily.cuts,ite_eq_left old]
        · change vertices.2+total.2+(check vertices.1 total.1).2+layoutWork n+(emptyCheck A w).2+8 ≤ _
          unfold budget
          omega
      · let fields := doubled A w total.1
        have old : ¬ RationalInstanceEdgeFactor.emptyCutAccepted A w = true := by
          rw [← emptyCheck_value]
          exact empty
        have equalFields : fields.1 = doubledFields A w := doubled_value A w total.1 (arcMass_value A w)
        obtain ⟨fitsFields,feeFields⟩ := doubled_bounds A w total.1 one fit totalFit
        have scans := MeasuredUnitBudgetFamily.scan_spec vertices.1 numeric A fields.1 (RetainedTapeInput.allPairs n)
          (width := 2*width+2) (sized.trans (by omega)) (fun e _ => fitsFields e)
        let family := MeasuredUnitBudgetFamily.build vertices.1 A fields.1
        have familyEq : family.1 = RationalNearUnitEdgeFamily.cuts A w := by
          change (MeasuredUnitBudgetFamily.scan vertices.1 A fields.1 (RetainedTapeInput.allPairs n)).1 = _
          rw [scans.1,equalFields]
          simp only [RationalNearUnitEdgeFamily.cuts,ite_eq_right old,RationalUnitBudgetEdgeFamily.quotaCuts]
        have feeFamily : family.2 ≤ MeasuredUnitBudgetFamily.scanBudget (2*width+2) (n*n) (4*n+2) := by
          have paid : family.2 ≤ MeasuredUnitBudgetFamily.scanBudget (2*width+2) (RetainedTapeInput.allPairs n).length family.1.length := scans.2
          have count : (RetainedTapeInput.allPairs n).length = n*n := by simp [RetainedTapeInput.allPairs]
          rw [count,familyEq] at paid
          exact paid.trans (by
            unfold MeasuredUnitBudgetFamily.scanBudget
            have length := (RationalNearUnitEdgeFamily.cuts_spec hn A w near).2.1
            gcongr)
        unfold prepare
        dsimp only
        rw [ite_eq_left hn,ite_eq_left pass,ite_eq_right empty,ite_eq_left ⟨hn,near⟩]
        refine ⟨congrArg some familyEq,?_⟩
        change vertices.2+total.2+(check vertices.1 total.1).2+layoutWork n+(emptyCheck A w).2+fields.2+family.2+12 ≤ _
        change fields.2 ≤ doubledBudget n width (massWidth n width) at feeFields
        unfold budget
        omega
    · have deny : ¬ (check vertices.1 total.1).1 = true := fun passed => near (valid.mp passed)
      unfold prepare
      dsimp only
      rw [ite_eq_left hn,ite_eq_right deny,ite_eq_right (fun accepted => near accepted.2)]
      refine ⟨rfl,?_⟩
      change vertices.2+total.2+(check vertices.1 total.1).2+layoutWork n+4 ≤ _
      unfold budget
      omega
  · rw [prepare,ite_eq_right hn,ite_eq_right (fun accepted => hn accepted.1)]
    refine ⟨rfl,?_⟩
    change 4 ≤ budget n width
    unfold budget
    omega

end DirectedFlowCutGap.MeasuredNearUnitEdgePreparation
