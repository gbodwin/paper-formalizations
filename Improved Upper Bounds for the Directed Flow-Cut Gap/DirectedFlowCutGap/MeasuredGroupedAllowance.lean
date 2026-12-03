import DirectedFlowCutGap.MeasuredCutFrequency
import DirectedFlowCutGap.MeasuredGridIndexSplit
import DirectedFlowCutGap.PhysicalCanonicalMask
import DirectedFlowCutGap.PhysicalAllowanceFields
import DirectedFlowCutGap.ActualGroupedMarginal

/-! Check a supplied allowance with the unreduced input numerators and
denominators. The common-denominator product is unnecessary for this check. -/
namespace DirectedFlowCutGap.MeasuredGroupedAllowance

open scoped NNReal
open BinaryArithmetic (Bits value)
open BinaryRational (Fraction StoredBounded decode)
open BinaryNaturalView (encode encode_bits encode_value encode_paid)
open BinaryVectorAccess (readMatrix readMatrix_paid)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open MeasuredCutFrequency (prepare count count_spec)

variable {n : Nat}

private def natural (b : Bits) : Fraction := ⟨b,[true],by decide⟩

private def compare (b size hits : Bits) (positive : 0 < value size) (w : Fraction) : Bool × Nat :=
  let allowed := BinaryRational.mul (natural b) w
  let result := BinaryRational.le ⟨hits,size,positive⟩ allowed.1
  (result.1,result.2+allowed.2+4)

private theorem compare_value (b size hits : Bits) (positive : 0 < value size) (w : Fraction) :
    (compare b size hits positive w).1 = true ↔
      (value hits : ℝ≥0) ≤ (value size : ℝ≥0)*(value b : ℝ≥0)*((decode w).value : ℝ≥0) := by
  have sizePos : (0 : ℝ≥0) < value size := by exact_mod_cast positive
  simp only [compare,BinaryRational.le_decode,BinaryRational.mul_decode,
    RawNonnegativeRational.Code.le_eq_true,RawNonnegativeRational.Code.value_mul]
  rw [← NNRat.cast_le (K := ℝ≥0),NNRat.cast_mul]
  have valueNat : ((decode (natural b)).value : ℝ≥0) = value b := by
    simp [natural,decode,RawNonnegativeRational.Code.value,BinaryArithmetic.value]
  rw [valueNat]
  change ((↑((value hits : ℚ≥0) / (value size : ℚ≥0)) : ℝ≥0) ≤ _) ↔ _
  rw [NNRat.cast_div,NNRat.cast_natCast,NNRat.cast_natCast,div_le_iff₀ sizePos]
  ring_nf

private def compareBudget (width : Nat) : Nat :=
  2048*(2*width+1+1)^2+2048*(width+1)^2+4

private theorem decode_bounded {x : Fraction} {width : Nat} (fits : StoredBounded x width) :
    (decode x).Bounded width := by
  exact ⟨(BinaryArithmetic.value_lt x.num).le.trans (Nat.pow_le_pow_right (by decide) fits.1),
    (BinaryArithmetic.value_lt x.den).le.trans (Nat.pow_le_pow_right (by decide) fits.2)⟩

private theorem compare_paid {b size hits : Bits} {w : Fraction} {width : Nat}
    (positive : 0 < value size) (word : b.length ≤ width) (one : 1 ≤ width)
    (slots : size.length ≤ width) (selected : hits.length ≤ width) (fits : StoredBounded w width) :
    (compare b size hits positive w).2 ≤ compareBudget width := by
  have integral : StoredBounded (natural b) width := ⟨word,one⟩
  let f : Fraction := ⟨hits,size,positive⟩
  have freq : StoredBounded f (2*width+1) :=
    ⟨selected.trans (by omega),slots.trans (by omega)⟩
  have mulBounded := BinaryRational.mul_stored_bounded
    (decode_bounded integral) (decode_bounded fits)
  have valueBound : StoredBounded (BinaryRational.mul (natural b) w).1 (2*width+1) := by
    simpa only [Nat.two_mul] using mulBounded
  exact Nat.add_le_add_right (Nat.add_le_add (BinaryRational.le_charge freq valueBound)
    (BinaryRational.mul_charge integral fits)) 4

private def checkArc (A : Adjacency n) (w : Weights n) (masks : List (Adjacency n))
    (b size : Bits) (positive : 0 < value size) (e : Fin n × Fin n) : Bool × Nat :=
  let actual := readMatrix A e.1 e.2
  if actual.1 then
    let length := readMatrix w e.1 e.2
    let hits := count masks e
    let accepted := compare b size hits.1 positive length.1
    (accepted.1,actual.2+length.2+hits.2+accepted.2+4)
  else (true,actual.2+4)

private theorem checkArc_value (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (b size : Bits) (positive : 0 < value size) (e : Fin n × Fin n) :
    (checkArc A w (prepare cuts).1 b size positive e).1 = true ↔
      e ∈ graphEdges (graph A) →
        (cuts.countP (fun row => decide (e ∈ row.edges)) : ℝ≥0) ≤
          (value size : ℝ≥0)*(value b : ℝ≥0)*weights w e := by
  have edge : e ∈ graphEdges (graph A) ↔ A[e.1.val][e.2.val] = true := mem_graphEdges _ _
  simp only [checkArc,BinaryVectorAccess.readMatrix_value,edge]
  cases actual : A[e.1.val][e.2.val] with
  | false => simp
  | true =>
    simp only [ite_true,true_implies]
    rw [compare_value,MeasuredCutFrequency.count_prepared]
    rfl

private def arcBudget (length width : Nat) : Nat :=
  4*BinaryVectorAccess.budget width+MeasuredCutFrequency.countBudget length width+compareBudget width+4

private theorem checkArc_paid (A : Adjacency n) (w : Weights n) (masks : List (Adjacency n))
    (b size : Bits) (positive : 0 < value size) (e : Fin n × Fin n) {width : Nat}
    (dimension : n.size ≤ width) (word : b.length ≤ width) (one : 1 ≤ width)
    (slots : size.length ≤ width) (rows : masks.length ≤ width)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (checkArc A w masks b size positive e).2 ≤ arcBudget masks.length width := by
  simp only [checkArc]
  have ar := readMatrix_paid A e.1 e.2 dimension dimension
  split
  · have mw := readMatrix_paid w e.1 e.2 dimension dimension
    have cs := count_spec masks e dimension
    have stored : StoredBounded (readMatrix w e.1 e.2).1 width := by simpa using fits e.1 e.2
    have checks := compare_paid positive word one slots (cs.2.1.trans rows) stored
    unfold arcBudget
    omega
  · unfold arcBudget
    omega

def run (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) : Bool × Nat :=
  let prepared := prepare cuts
  let size := encode cuts.length
  let accepts := (RetainedTapeInput.allPairs n).map fun e =>
    checkArc A w prepared.1 b size.1 ((encode_value cuts.length).symm ▸ positive) e
  (accepts.all Prod.fst,prepared.2+size.2+(accepts.map Prod.snd).sum+8*n*n+4)

theorem run_value (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) :
    (run A w cuts positive b).1 = true ↔
      ∀ e ∈ graphEdges (graph A),
        ((cuts.map GroupedCutRows.edges).countP (fun cut => decide (e ∈ cut)) : ℝ≥0) ≤
          cuts.length*(value b : ℝ≥0)*weights w e := by
  simp only [run,List.all_eq_true,List.forall_mem_map,RetainedTapeInput.mem_allPairs,true_implies,
    checkArc_value,encode_value,List.countP_map,Function.comp_def]

def budget (n length width : Nat) : Nat :=
  length*(maskBudget n+4)+4+16*(width+1)^2+n*n*arcBudget length width+8*n*n+4
where
  maskBudget := MeasuredGroupedCutMask.maskBudget

theorem budget_mono {n m l k width : Nat} (vertices : n ≤ m) (cuts : l ≤ k) :
    budget n l width ≤ budget m k width := by
  unfold budget arcBudget budget.maskBudget MeasuredCutFrequency.countBudget PaidMaskCount.tallyBudget
  gcongr
  exact MeasuredGroupedCutMask.maskBudget_mono vertices

theorem run_paid (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) {width : Nat}
    (dimension : n.size ≤ width) (word : b.length ≤ width) (one : 1 ≤ width)
    (rows : cuts.length ≤ width) (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (run A w cuts positive b).2 ≤ budget n cuts.length width := by
  let size := encode cuts.length
  have sizeWidth : size.1.length ≤ width := by
    simpa only [size,encode_bits,Nat.size_eq_bits_len] using
      (BinaryNaturalOperations.size_le_self cuts.length).trans rows
  have sizeFee : size.2 ≤ 16*(width+1)^2 :=
    (encode_paid cuts.length).trans (by gcongr; exact (BinaryNaturalOperations.size_le_self _).trans rows)
  have len : (prepare cuts).1.length = cuts.length := by rw [(MeasuredCutFrequency.prepare_spec cuts).1,List.length_map]
  let accepts := (RetainedTapeInput.allPairs n).map fun e =>
    checkArc A w (prepare cuts).1 b size.1 ((encode_value cuts.length).symm ▸ positive) e
  let fees := accepts.map Prod.snd
  have each (fee : Nat) (member : fee ∈ fees) : fee ≤ arcBudget cuts.length width := by
    obtain ⟨checked,present,rfl⟩ := List.mem_map (f := Prod.snd) |>.mp member
    obtain ⟨e,_,same⟩ := List.mem_map.mp (show checked ∈ accepts from present)
    rw [← same]
    simpa only [len] using checkArc_paid A w _ b size.1 _ e dimension word one sizeWidth (len.trans_le rows) fits
  have total := List.sum_le_length_nsmul fees _ each
  have amount : fees.length = n*n := by simp [fees,accepts,RetainedTapeInput.allPairs]
  rw [amount,nsmul_eq_mul] at total
  change (prepare cuts).2+size.2+fees.sum+8*n*n+4 ≤ _
  unfold budget
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (MeasuredCutFrequency.prepare_spec cuts).2 sizeFee) total) _) _

theorem run_actual (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits)
    (same : cuts.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w) :
    (run A w cuts positive b).1 = true ↔ ActualGroupedMarginal.allowance A w ≤ value b := by
  have len : cuts.length = (TwoSidedGroupedDistanceCover.family A w).length := by
    simpa only [List.length_map] using congrArg List.length same
  rw [run_value,ActualGroupedMarginal.allowance_iff,same,len]
  rfl

private def grid (n : Nat) : List ((Fin n × Fin n) × Nat) :=
  List.ofFn (MeasuredGridIndexSplit.split (n := n))

private theorem grid_value (n : Nat) :
    (grid n).map Prod.fst = RetainedTapeInput.allPairs n := by
  rw [grid,List.map_ofFn,RetainedTapeInput.allPairs]
  congr 1
  funext i
  exact MeasuredGridIndexSplit.split_value i

def runCharged (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) : Bool × Nat :=
  let prepared := prepare cuts
  let size := encode cuts.length
  let indexes := grid n
  let accepts := indexes.map fun entry =>
    checkArc A w prepared.1 b size.1 ((encode_value cuts.length).symm ▸ positive) entry.1
  (accepts.all Prod.fst,prepared.2+size.2+(accepts.map Prod.snd).sum+8*n*n+4+
    (indexes.map Prod.snd).sum+4)

private theorem charged_checks (n : Nat) {Z : Type} (check : Fin n × Fin n → Z) :
    (grid n).map (fun i => check i.1) = (RetainedTapeInput.allPairs n).map check := by
  rw [← grid_value n,List.map_map]
  rfl

theorem runCharged_value (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) :
    (runCharged A w cuts positive b).1 = (run A w cuts positive b).1 := by
  simp only [runCharged,run,charged_checks]

def gridBudget (n width : Nat) : Nat :=
  n*n*MeasuredGridIndexSplit.budget width+4

theorem runCharged_extra (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) {width : Nat} (dimension : n.size ≤ width) :
    (runCharged A w cuts positive b).2 ≤ (run A w cuts positive b).2+gridBudget n width := by
  let fees := (grid n).map Prod.snd
  have each (fee : Nat) (present : fee ∈ fees) : fee ≤ MeasuredGridIndexSplit.budget width := by
    obtain ⟨indexed,listed,rfl⟩ := List.mem_map.mp present
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp listed
    exact MeasuredGridIndexSplit.split_paid i dimension
  have count : fees.length = n*n := by simp [fees,grid]
  have paid := List.sum_le_length_nsmul fees _ each
  rw [count,nsmul_eq_mul] at paid
  let tariff := (run A w cuts positive b).2
  unfold runCharged run gridBudget
  simp only [charged_checks]
  change tariff+fees.sum+4 ≤ tariff+(n*n*MeasuredGridIndexSplit.budget width+4)
  have bounded : fees.sum ≤ n*n*MeasuredGridIndexSplit.budget width := paid
  simpa only [Nat.add_assoc] using Nat.add_le_add_left (Nat.add_le_add_right bounded 4) tariff

theorem runCharged_paid (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) {width : Nat}
    (dimension : n.size ≤ width) (word : b.length ≤ width) (one : 1 ≤ width)
    (rows : cuts.length ≤ width) (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (runCharged A w cuts positive b).2 ≤ budget n cuts.length width+gridBudget n width :=
  (runCharged_extra A w cuts positive b dimension).trans
    (Nat.add_le_add_right (run_paid A w cuts positive b dimension word one rows fits) _)

private def physicalArc (A : Adjacency n) (w : Weights n)
    (masks : List (CachedReferenceExecution.FastState 1))
    (b size : Bits) (positive : 0 < value size) (i : Fin (n*n)) : Bool × Nat :=
  let coordinate := MeasuredGridIndexSplit.split i
  let actual := readMatrix A coordinate.1.1 coordinate.1.2
  if actual.1 then
    let length := readMatrix w coordinate.1.1 coordinate.1.2
    let hits := PhysicalCanonicalMask.count masks i
    let accepted := compare b size hits.1 positive length.1
    (accepted.1,coordinate.2+actual.2+length.2+hits.2+accepted.2+4)
  else (true,coordinate.2+actual.2+4)

private theorem physicalArc_value (A : Adjacency n) (w : Weights n)
    (cuts : List (GroupedCutRows n)) (b size : Bits) (positive : 0 < value size) (i : Fin (n*n)) :
    let e := finProdFinEquiv.symm i
    (physicalArc A w (PhysicalCanonicalMask.prepareMasks cuts).1 b size positive i).1 = true ↔
      e ∈ graphEdges (graph A) →
        (cuts.countP (fun row => decide (e ∈ row.edges)) : ℝ≥0) ≤
          (value size : ℝ≥0)*(value b : ℝ≥0)*weights w e := by
  let e : Fin n × Fin n := finProdFinEquiv.symm i
  have edge : e ∈ graphEdges (graph A) ↔ A[e.1.val][e.2.val] = true := mem_graphEdges _ _
  dsimp only
  change (physicalArc A w (PhysicalCanonicalMask.prepareMasks cuts).1 b size positive i).1 = true ↔
    e ∈ graphEdges (graph A) → _ ≤ _
  simp only [physicalArc,MeasuredGridIndexSplit.split_value,BinaryVectorAccess.readMatrix_value,edge]
  change _ ↔ A[e.1.val][e.2.val] = true → _
  cases actual : A[e.1.val][e.2.val] with
  | false => simp
  | true =>
    simp only [ite_true,true_implies]
    rw [compare_value,(PhysicalCanonicalMask.count_spec cuts i).1]
    rfl

private def physicalArcBudget (n length width : Nat) : Nat :=
  MeasuredGridIndexSplit.budget width+4*BinaryVectorAccess.budget width+
    PhysicalCanonicalMask.countBudget n length+compareBudget width+4

private theorem physicalArc_paid (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (b size : Bits) (positive : 0 < value size) (i : Fin (n*n)) {width : Nat}
    (dimension : n.size ≤ width) (word : b.length ≤ width) (one : 1 ≤ width)
    (slots : size.length ≤ width) (rows : cuts.length ≤ width)
    (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (physicalArc A w (PhysicalCanonicalMask.prepareMasks cuts).1 b size positive i).2 ≤
      physicalArcBudget n cuts.length width := by
  let coordinate := MeasuredGridIndexSplit.split i
  have index : coordinate.2 ≤ MeasuredGridIndexSplit.budget width :=
    MeasuredGridIndexSplit.split_paid i dimension
  have actual := readMatrix_paid A coordinate.1.1 coordinate.1.2 dimension dimension
  unfold physicalArc
  dsimp only
  split
  · have length := readMatrix_paid w coordinate.1.1 coordinate.1.2 dimension dimension
    have stored : StoredBounded (readMatrix w coordinate.1.1 coordinate.1.2).1 width := by
      simpa only [BinaryVectorAccess.readMatrix_value] using fits coordinate.1.1 coordinate.1.2
    obtain ⟨_,hits,tariff⟩ := PhysicalCanonicalMask.count_spec cuts i
    have compared := compare_paid positive word one slots (hits.trans rows) stored
    change coordinate.2+(readMatrix A coordinate.1.1 coordinate.1.2).2+
      (readMatrix w coordinate.1.1 coordinate.1.2).2+
      (PhysicalCanonicalMask.count (PhysicalCanonicalMask.prepareMasks cuts).1 i).2+
      (compare b size (PhysicalCanonicalMask.count (PhysicalCanonicalMask.prepareMasks cuts).1 i).1
        positive (readMatrix w coordinate.1.1 coordinate.1.2).1).2+4 ≤ _
    unfold physicalArcBudget
    omega
  · change coordinate.2+(readMatrix A coordinate.1.1 coordinate.1.2).2+4 ≤ _
    unfold physicalArcBudget
    omega

def runPhysical (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) : Bool × Nat :=
  let prepared := PhysicalCanonicalMask.prepareMasks cuts
  let size := encode cuts.length
  let accepts := List.ofFn fun i : Fin (n*n) =>
    physicalArc A w prepared.1 b size.1 ((encode_value cuts.length).symm ▸ positive) i
  (accepts.all Prod.fst,prepared.2+size.2+(accepts.map Prod.snd).sum+8*n*n+4)

theorem runPhysical_value (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) :
    (runPhysical A w cuts positive b).1 = (run A w cuts positive b).1 := by
  apply Bool.eq_iff_iff.mpr
  rw [run_value]
  simp only [runPhysical,List.all_eq_true]
  constructor
  · intro accepted e edge
    let i : Fin (n*n) := finProdFinEquiv e
    have checked := accepted _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have arcs := (physicalArc_value A w cuts b (encode cuts.length).1
      ((encode_value cuts.length).symm ▸ positive) i).mp checked
    simpa only [i,Equiv.symm_apply_apply,encode_value,List.countP_map,Function.comp_def] using arcs
      (by simpa only [i,Equiv.symm_apply_apply] using edge)
  · intro allowed item found
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp found
    apply (physicalArc_value A w cuts b (encode cuts.length).1 ((encode_value cuts.length).symm ▸ positive) i).mpr
    intro edge
    simpa only [encode_value,List.countP_map,Function.comp_def] using allowed (finProdFinEquiv.symm i) edge

def physicalBudget (n length width : Nat) : Nat :=
  PhysicalCanonicalMask.prepareMasksBudget n length+16*(width+1)^2+
    n*n*physicalArcBudget n length width+8*n*n+4

theorem runPhysical_paid (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) {width : Nat}
    (dimension : n.size ≤ width) (word : b.length ≤ width) (one : 1 ≤ width)
    (rows : cuts.length ≤ width) (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (runPhysical A w cuts positive b).2 ≤ physicalBudget n cuts.length width := by
  let size := encode cuts.length
  have sizeWidth : size.1.length ≤ width := by
    simpa only [size,encode_bits,Nat.size_eq_bits_len] using
      (BinaryNaturalOperations.size_le_self cuts.length).trans rows
  have sizeFee : size.2 ≤ 16*(width+1)^2 :=
    (encode_paid cuts.length).trans (by gcongr; exact (BinaryNaturalOperations.size_le_self _).trans rows)
  let accepts := List.ofFn fun i : Fin (n*n) =>
    physicalArc A w (PhysicalCanonicalMask.prepareMasks cuts).1 b size.1
      ((encode_value cuts.length).symm ▸ positive) i
  let fees := accepts.map Prod.snd
  have each (fee : Nat) (member : fee ∈ fees) : fee ≤ physicalArcBudget n cuts.length width := by
    obtain ⟨checked,present,rfl⟩ := List.mem_map.mp member
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp present
    exact physicalArc_paid A w cuts b size.1 _ i dimension word one sizeWidth rows fits
  have total := List.sum_le_length_nsmul fees _ each
  have amount : fees.length = n*n := by simp [fees,accepts]
  rw [amount,nsmul_eq_mul] at total
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (PhysicalCanonicalMask.prepareMasks_paid cuts) sizeFee) total) _) _

theorem physicalBudget_mono {n m l k width : Nat} (vertices : n ≤ m) (cuts : l ≤ k) :
    physicalBudget n l width ≤ physicalBudget m k width := by
  have packed := PhysicalCanonicalMask.prepareMasksBudget_mono vertices cuts
  have counted := PhysicalCanonicalMask.countBudget_mono vertices cuts
  unfold physicalBudget physicalArcBudget
  gcongr

private def storedArc (fields : PhysicalAllowanceFields.Store)
    (masks : List (CachedReferenceExecution.FastState 1))
    (b size : Bits) (positive : 0 < value size) (i : Fin (n*n)) : Bool × Nat :=
  let actual := PhysicalAllowanceFields.flag fields i
  if actual.1 then
    let raw := PhysicalAllowanceFields.fraction fields i
    match raw.1 with
    | none => (false,actual.2+raw.2+4)
    | some weight =>
      let hits := PhysicalCanonicalMask.count masks i
      let accepted := compare b size hits.1 positive weight
      (accepted.1,actual.2+raw.2+hits.2+accepted.2+4)
  else (true,actual.2+4)

private theorem storedArc_value (A : Adjacency n) (w : Weights n)
    (cuts : List (GroupedCutRows n)) (b size : Bits) (positive : 0 < value size) (i : Fin (n*n))
    {width : Nat} (sizes : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    let e := finProdFinEquiv.symm i
    (storedArc (PhysicalAllowanceFields.prepare A w).1 (PhysicalCanonicalMask.prepareMasks cuts).1
      b size positive i).1 = true ↔
      e ∈ graphEdges (graph A) →
        (cuts.countP (fun row => decide (e ∈ row.edges)) : ℝ≥0) ≤
          (value size : ℝ≥0)*(value b : ℝ≥0)*weights w e := by
  let e : Fin n × Fin n := finProdFinEquiv.symm i
  have edge : e ∈ graphEdges (graph A) ↔ A[e.1.val][e.2.val] = true := mem_graphEdges _ _
  have flag : (PhysicalAllowanceFields.flag (PhysicalAllowanceFields.prepare A w).1 i).1 =
      A[e.1.val][e.2.val] := (PhysicalAllowanceFields.flag_spec A w i).1
  have payload : (PhysicalAllowanceFields.fraction (PhysicalAllowanceFields.prepare A w).1 i).1 =
      some w[e.1.val][e.2.val] := (PhysicalAllowanceFields.fraction_spec A w i sizes).1
  change _ ↔ e ∈ graphEdges (graph A) → _
  simp only [storedArc,flag,edge,payload]
  cases needed : A[e.1.val][e.2.val] with
  | false => simp
  | true =>
    simp only [ite_true,true_implies]
    rw [compare_value,(PhysicalCanonicalMask.count_spec cuts i).1]
    rfl

private def storedArcBudget (n length width : Nat) : Nat :=
  PhysicalAllowanceFields.flagBudget n+PhysicalAllowanceFields.fractionBudget n width+
    PhysicalCanonicalMask.countBudget n length+compareBudget width+4

private theorem storedArc_paid (A : Adjacency n) (w : Weights n)
    (cuts : List (GroupedCutRows n)) (b size : Bits) (positive : 0 < value size) (i : Fin (n*n))
    {width : Nat} (word : b.length ≤ width) (one : 1 ≤ width) (slots : size.length ≤ width)
    (rows : cuts.length ≤ width) (sizes : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (storedArc (PhysicalAllowanceFields.prepare A w).1 (PhysicalCanonicalMask.prepareMasks cuts).1
      b size positive i).2 ≤ storedArcBudget n cuts.length width := by
  let fields := (PhysicalAllowanceFields.prepare A w).1
  let e : Fin n × Fin n := finProdFinEquiv.symm i
  let weight := w[e.1.val][e.2.val]
  let flag := PhysicalAllowanceFields.flag fields i
  let raw := PhysicalAllowanceFields.fraction fields i
  obtain ⟨_,flagPaid⟩ := PhysicalAllowanceFields.flag_spec A w i
  obtain ⟨seen,rawPaid⟩ := PhysicalAllowanceFields.fraction_spec A w i sizes
  change raw.1 = some weight at seen
  change flag.2 ≤ _ at flagPaid
  change raw.2 ≤ _ at rawPaid
  let masks := (PhysicalCanonicalMask.prepareMasks cuts).1
  change (storedArc fields masks b size positive i).2 ≤ _
  unfold storedArc
  dsimp only
  split
  · change (match raw.1 with
      | none => (false,flag.2+raw.2+4)
      | some q =>
        let hits := PhysicalCanonicalMask.count masks i
        let accepted := compare b size hits.1 positive q
        (accepted.1,flag.2+raw.2+hits.2+accepted.2+4)).2 ≤ _
    rw [seen]
    obtain ⟨_,hits,hitFee⟩ := PhysicalCanonicalMask.count_spec cuts i
    have checkFee := compare_paid positive word one slots (hits.trans rows) (sizes e.1 e.2)
    change (PhysicalCanonicalMask.count masks i).2 ≤ _ at hitFee
    change (compare b size (PhysicalCanonicalMask.count masks i).1 positive weight).2 ≤ _ at checkFee
    unfold storedArcBudget
    dsimp only
    omega
  · change flag.2+4 ≤ _
    unfold storedArcBudget
    omega

private def runPreparedFields (fields : PhysicalAllowanceFields.Store × Nat) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) : Bool × Nat :=
  let prepared := PhysicalCanonicalMask.prepareMasks cuts
  let size := encode cuts.length
  let accepts := List.ofFn fun i : Fin (n*n) =>
    storedArc fields.1 prepared.1 b size.1 ((encode_value cuts.length).symm ▸ positive) i
  (accepts.all Prod.fst,fields.2+prepared.2+size.2+(accepts.map Prod.snd).sum+8*n*n+4)

def runWithStoredFields (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) : Bool × Nat :=
  runPreparedFields (PhysicalAllowanceFields.prepare A w) cuts positive b

def runWithFlatFields (A : Adjacency n) (w : Vector Fraction (n*n)) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) : Bool × Nat :=
  runPreparedFields (PhysicalAllowanceFields.prepareFlat A w) cuts positive b

/-- Check marginals with a bank that has already been prepared and charged. -/
def runWithReadyFields (store : PhysicalAllowanceFields.Store) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) : Bool × Nat :=
  runPreparedFields (store,0) cuts positive b

theorem runWithReadyFields_refines (A : Adjacency n) (w : Vector Fraction (n*n)) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) :
    let stored := PhysicalAllowanceFields.prepareFlat A w
    (runWithReadyFields stored.1 cuts positive b).1 = (runWithFlatFields A w cuts positive b).1 ∧
      (runWithReadyFields stored.1 cuts positive b).2+stored.2 = (runWithFlatFields A w cuts positive b).2 := by
  simp only [runWithReadyFields,runWithFlatFields,runPreparedFields,true_and,Nat.zero_add]
  omega

theorem runWithFlatFields_refines (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) :
    (runWithFlatFields A w.flatten cuts positive b).1 = (runWithStoredFields A w cuts positive b).1 ∧
      (runWithFlatFields A w.flatten cuts positive b).2 ≤ (runWithStoredFields A w cuts positive b).2 := by
  simp only [runWithFlatFields,runWithStoredFields,runPreparedFields,PhysicalAllowanceFields.prepareFlat_state,
    true_and]
  have paid := PhysicalAllowanceFields.prepareFlat_le A w
  omega

private theorem finite_width (w : Weights n) :
    ∃ width, ∀ s t : Fin n, StoredBounded w[s.val][t.val] width := by
  let need (edge : Fin n × Fin n) :=
    max w[edge.1.val][edge.2.val].num.length w[edge.1.val][edge.2.val].den.length
  refine ⟨Finset.univ.sup need,fun s t => ?_⟩
  have bound : need (s,t) ≤ (Finset.univ : Finset (Fin n × Fin n)).sup need :=
    Finset.le_sup (f := need) (Finset.mem_univ (s,t))
  exact ⟨(le_max_left _ _).trans bound,(le_max_right _ _).trans bound⟩

theorem runWithStoredFields_value (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) :
    (runWithStoredFields A w cuts positive b).1 = (run A w cuts positive b).1 := by
  obtain ⟨_,sizes⟩ := finite_width w
  apply Bool.eq_iff_iff.mpr
  rw [run_value]
  simp only [runWithStoredFields,runPreparedFields,List.all_eq_true]
  constructor
  · intro accepted e edge
    let i : Fin (n*n) := finProdFinEquiv e
    have checked := accepted _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have arcs := (storedArc_value A w cuts b (encode cuts.length).1
      ((encode_value cuts.length).symm ▸ positive) i sizes).mp checked
    simpa only [i,Equiv.symm_apply_apply,encode_value,List.countP_map,Function.comp_def] using arcs
      (by simpa only [i,Equiv.symm_apply_apply] using edge)
  · intro allowed item found
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp found
    apply (storedArc_value A w cuts b (encode cuts.length).1
      ((encode_value cuts.length).symm ▸ positive) i sizes).mpr
    intro edge
    simpa only [encode_value,List.countP_map,Function.comp_def] using allowed (finProdFinEquiv.symm i) edge

def storedFieldsBudget (n length width : Nat) : Nat :=
  PhysicalAllowanceFields.prepareBudget n width+PhysicalCanonicalMask.prepareMasksBudget n length+
    16*(width+1)^2+n*n*storedArcBudget n length width+8*n*n+4

theorem runWithStoredFields_paid (A : Adjacency n) (w : Weights n) (cuts : List (GroupedCutRows n))
    (positive : 0 < cuts.length) (b : Bits) {width : Nat}
    (dimension : n.size ≤ width) (word : b.length ≤ width) (one : 1 ≤ width)
    (rows : cuts.length ≤ width) (fits : ∀ s t : Fin n, StoredBounded w[s.val][t.val] width) :
    (runWithStoredFields A w cuts positive b).2 ≤ storedFieldsBudget n cuts.length width := by
  let size := encode cuts.length
  have sizeWidth : size.1.length ≤ width := by
    simpa only [size,encode_bits,Nat.size_eq_bits_len] using
      (BinaryNaturalOperations.size_le_self cuts.length).trans rows
  have sizeFee : size.2 ≤ 16*(width+1)^2 :=
    (encode_paid cuts.length).trans (by gcongr; exact (BinaryNaturalOperations.size_le_self _).trans rows)
  let accepts := List.ofFn fun i : Fin (n*n) =>
    storedArc (PhysicalAllowanceFields.prepare A w).1 (PhysicalCanonicalMask.prepareMasks cuts).1 b size.1
      ((encode_value cuts.length).symm ▸ positive) i
  let fees := accepts.map Prod.snd
  have each (fee : Nat) (member : fee ∈ fees) : fee ≤ storedArcBudget n cuts.length width := by
    obtain ⟨checked,present,rfl⟩ := List.mem_map.mp member
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp present
    exact storedArc_paid A w cuts b size.1 _ i word one sizeWidth rows fits
  have total := List.sum_le_length_nsmul fees _ each
  have amount : fees.length = n*n := by simp [fees,accepts]
  rw [amount,nsmul_eq_mul] at total
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (PhysicalAllowanceFields.prepare_paid A w dimension fits)
      (PhysicalCanonicalMask.prepareMasks_paid cuts)) sizeFee) total) _) _

theorem storedFieldsBudget_mono {n m l k width : Nat} (vertices : n ≤ m) (cuts : l ≤ k) :
    storedFieldsBudget n l width ≤ storedFieldsBudget m k width := by
  have prepared := PhysicalAllowanceFields.prepareBudget_mono vertices (le_refl width)
  have flags := PhysicalAllowanceFields.flagBudget_mono vertices
  have fields := PhysicalAllowanceFields.fractionBudget_mono vertices (le_refl width)
  have masks := PhysicalCanonicalMask.prepareMasksBudget_mono vertices cuts
  have count := PhysicalCanonicalMask.countBudget_mono vertices cuts
  unfold storedFieldsBudget storedArcBudget
  gcongr

end DirectedFlowCutGap.MeasuredGroupedAllowance
