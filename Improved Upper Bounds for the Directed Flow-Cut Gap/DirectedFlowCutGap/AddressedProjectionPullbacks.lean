import DirectedFlowCutGap.AddressedProjectionFields
import DirectedFlowCutGap.BinaryMaskProjections

/-! Both label comparisons and selection bits come from the addressed
stores of the actual projection inputs. The earlier mask and fee survive. -/
namespace DirectedFlowCutGap.AddressedProjectionPullbacks

open AddressedProjectionFields (Fields pack readLabel readMask pack_paid readLabel_spec readMask_spec)
open EncodedUnitCostReplication (Clone retainedIndices fiberScan_work)
open BinaryMaskProjections (projectWithTests projectWithTests_paid projectWithTests_refines budgetWithChild)
open BinaryMaskScans (coreReading fiberReading readScanBudget)

private def width {R : Type*} [Semiring R] (rows slots : R) : R :=
  rows*(20*slots+20)+34*slots+3*rows+22

private def project {A : Type} {m N : ℕ} (labels : Vector A N) (key : A → ℕ)
    (mask : Vector Bool N) (row : Fields → List (Fin N) → Fin m → (Bool × ℕ) × ℕ) :
    (Vector Bool m × ℕ) × ℕ :=
  let stored := pack labels key mask
  let result := projectWithTests mask 0 (row stored.1)
  (result.1,result.2+stored.2+4)

def core {A : Type} {n N : ℕ} (labels : Vector A N) (key : A → Fin (3*n)) (mask : Vector Bool N) :
    (Vector Bool n × ℕ) × ℕ :=
  project labels (fun label => (key label).val) mask fun data walk v =>
    coreReading (readLabel data) (readMask data) v walk

def fiber {m N : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) N) (mask : Vector Bool N) :
    (Vector Bool m × ℕ) × ℕ :=
  project labels (fun label => label.1.val) mask fun data walk v =>
    fiberReading (readLabel data) (readMask data) v walk

private theorem core_width {A : Type} {n N : ℕ} (labels : Vector A N) (key : A → Fin (3*n)) (i : Fin N) :
    (key labels[i.val]).val.size ≤ width n N := by
  apply (BinaryNaturalOperations.size_le_self _).trans
  have label := (key labels[i.val]).isLt.le
  unfold width
  omega

private theorem fiber_width {m N : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) N) (i : Fin N) :
    labels[i.val].1.val.size ≤ width m N := by
  apply (BinaryNaturalOperations.size_le_self _).trans
  have label := labels[i.val].1.isLt.le
  unfold width
  omega

private theorem core_row {A : Type} {n N : ℕ} (labels : Vector A N) (key : A → Fin (3*n))
    (mask : Vector Bool N) (v : Fin n) (walk : List (Fin N)) :
    let data := (pack labels (fun label => (key label).val) mask).1
    (coreReading (readLabel data) (readMask data) v walk).1=
      (BinaryMaskScans.coreFromLabels labels key mask v walk).1 :=
  BinaryMaskScans.coreReading_value labels key mask _ _
    (fun i => (readLabel_spec labels _ mask (core_width labels key) i).1)
    (fun i => (readMask_spec labels _ mask i).1) v walk

private theorem fiber_row {m N : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) N) (mask : Vector Bool N)
    (v : Fin m) (walk : List (Fin N)) :
    let data := (pack labels (fun label => label.1.val) mask).1
    (fiberReading (readLabel data) (readMask data) v walk).1=
      (BinaryMaskScans.fiber labels mask v walk).1 :=
  BinaryMaskScans.fiberReading_value labels mask _ _
    (fun i => (readLabel_spec labels _ mask (fiber_width labels) i).1)
    (fun i => (readMask_spec labels _ mask i).1) v walk

theorem core_value {A : Type} {n N : ℕ} (labels : Vector A N) (key : A → Fin (3*n)) (mask : Vector Bool N) :
    (core labels key mask).1=(BinaryMaskProjections.coreFromLabels labels key mask 0).1 :=
  projectWithTests_refines mask 0 _ _ (fun walk v => core_row labels key mask v walk)
    (fun walk v => BinaryMaskScans.coreFromLabels_fee labels key mask v walk)

theorem fiber_value {m N : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) N) (mask : Vector Bool N) :
    (fiber labels mask).1=(BinaryMaskProjections.fiber labels mask 0).1 := by
  apply projectWithTests_refines mask 0 _ _ (fun walk v => fiber_row labels mask v walk)
  intro walk v
  rw [BinaryMaskScans.fiber_value k,fiberScan_work]

private def rowBudget {R : Type*} [Semiring R] (m N : R) : R :=
  let B := width m N
  N*readScanBudget B (AddressedProjectionFields.labelBudget N B) (AddressedProjectionFields.maskBudget N)+1

def budget {R : Type*} [Semiring R] (m N per : R) : R :=
  budgetWithChild m N per (width m N) (rowBudget m N)+
    AddressedProjectionFields.packBudget N (width m N)+4

private theorem project_paid {A : Type} {m N per : ℕ} (labels : Vector A N) (key : A → ℕ)
    (mask : Vector Bool N) (row : Fields → List (Fin N) → Fin m → (Bool × ℕ) × ℕ)
    (fit : ∀ i : Fin N, (key labels[i.val]).size ≤ width m N)
    (fee : ∀ walk v, (row (pack labels key mask).1 walk v).1.2=per*walk.length+1)
    (each : ∀ v, (row (pack labels key mask).1 (retainedIndices mask) v).2 ≤ rowBudget m N)
    (per_cap : per ≤ 20) : (project labels key mask row).2 ≤ budget m N per := by
  let B := width m N
  have size : N.size ≤ B := (BinaryNaturalOperations.size_le_self _).trans (by unfold B width; omega)
  have address : (0+2*N).size ≤ B := (BinaryNaturalOperations.size_le_self _).trans (by unfold B width; omega)
  have length : (m*(per*N+20)+14*N+20).size ≤ B := by
    apply (BinaryNaturalOperations.size_le_self _).trans
    have scale := Nat.mul_le_mul_left m (Nat.add_le_add_right (Nat.mul_le_mul_right N per_cap) 20)
    unfold B width
    omega
  have cost := projectWithTests_paid mask 0 (row (pack labels key mask).1) fee each size address length
  exact Nat.add_le_add_right (Nat.add_le_add cost (pack_paid labels key mask fit)) 4

theorem core_paid {A : Type} {n N : ℕ} (labels : Vector A N) (key : A → Fin (3*n)) (mask : Vector Bool N) :
    (core labels key mask).2 ≤ budget n N 20 := by
  let data := (pack labels (fun item => (key item).val) mask).1
  let B := width n N
  apply project_paid labels _ mask _ (core_width labels key) _ _ le_rfl
  · intro walk v
    rw [core_row labels key mask v walk,BinaryMaskScans.coreFromLabels_fee]
  · intro v
    have label (i : Fin N) := readLabel_spec labels (fun item => (key item).val) mask (core_width labels key) i
    have bit (i : Fin N) := readMask_spec labels (fun item => (key item).val) mask i
    have labelFits (i : Fin N) : (readLabel data i).1.size ≤ B := (label i).1 ▸ core_width labels key i
    have port : (3*n).size ≤ B := (BinaryNaturalOperations.size_le_self _).trans (by unfold B width; omega)
    have scan : (N*20+1).size ≤ B := (BinaryNaturalOperations.size_le_self _).trans (by unfold B width; omega)
    have step : (20 : ℕ).size ≤ B := (BinaryNaturalOperations.size_le_self _).trans (by unfold B width; omega)
    have count := BinaryIndexList.retained_length mask
    have result := BinaryMaskScans.coreReading_paid (readLabel data) (readMask data) v
      (retainedIndices mask) count.le labelFits port (fun i => (label i).2) (fun i => (bit i).2) scan step
    rw [count] at result
    exact result

theorem fiber_paid {m N : ℕ} {k : Vector ℕ m} (labels : Vector (Clone k) N) (mask : Vector Bool N) :
    (fiber labels mask).2 ≤ budget m N 9 := by
  let data := (pack labels (fun item => item.1.val) mask).1
  let B := width m N
  apply project_paid labels _ mask _ (fiber_width labels) _ _ (by decide)
  · intro walk v
    rw [fiber_row labels mask v walk,BinaryMaskScans.fiber_value k,fiberScan_work]
  · intro v
    have label (i : Fin N) := readLabel_spec labels (fun item => item.1.val) mask (fiber_width labels) i
    have bit (i : Fin N) := readMask_spec labels (fun item => item.1.val) mask i
    have labelFits (i : Fin N) : (readLabel data i).1.size ≤ B := (label i).1 ▸ fiber_width labels i
    have port : m.size ≤ B := (BinaryNaturalOperations.size_le_self _).trans (by unfold B width; omega)
    have scan : (N*9+1).size ≤ B := (BinaryNaturalOperations.size_le_self _).trans (by unfold B width; omega)
    have step : (9 : ℕ).size ≤ B := (BinaryNaturalOperations.size_le_self _).trans (by unfold B width; omega)
    have count := BinaryIndexList.retained_length mask
    have result := BinaryMaskScans.fiberReading_paid (readLabel data) (readMask data) v
      (retainedIndices mask) count.le labelFits port (fun i => (label i).2) (fun i => (bit i).2) scan step
    rw [count] at result
    exact result

open Polynomial
open EncodedUnitCostPreparation (Prepared)
open EncodedUnitCostReplication (Replica cloneList fullFiberMaskWithCost_work)
open CachedScalarRead (sumMeasured sum_value sum_paid)

theorem budget_mono {m m' N N' per : ℕ} (rows : m ≤ m') (slots : N ≤ N') :
    budget m N per ≤ budget m' N' per := by
  have bits : width m N ≤ width m' N' := by unfold width; gcongr
  have labels := AddressedProjectionFields.labelBudget_mono slots bits
  have flags := AddressedProjectionFields.maskBudget_mono slots
  have setup := AddressedProjectionFields.packBudget_mono slots bits
  have work : rowBudget m N ≤ rowBudget m' N' :=
    Nat.add_le_add_right (Nat.mul_le_mul slots (BinaryMaskScans.readScanBudget_mono bits labels flags)) 1
  unfold budget budgetWithChild BinaryIndexList.checkedBudget BinaryIndexList.decodeStep
    BinaryArrayBatch.childCeiling BinaryRawRational.budget
  gcongr

theorem budget_eval (m N per : Polynomial ℕ) (x : ℕ) :
    (budget m N per).eval x=budget (m.eval x) (N.eval x) (per.eval x) := by
  simp only [budget,rowBudget,width,BinaryMaskProjections.budgetWithChild_eval,
    AddressedProjectionFields.packBudget_eval,AddressedProjectionFields.labelBudget_eval,
    AddressedProjectionFields.maskBudget_eval,BinaryMaskScans.readScanBudget_eval,
    eval_add,eval_mul,eval_ofNat,eval_one]

theorem prepared_core_value {n : ℕ} (prepared : Prepared n) (mask : Vector Bool prepared.size) :
    (core prepared.ports id mask).1=prepared.pullbackMaskWithCost mask :=
  (core_value prepared.ports id mask).trans (BinaryMaskProjections.core_value prepared mask 0)

def sample {n : ℕ} (prepared : Prepared n) (counts : Vector ℕ prepared.size) (replica : Replica counts)
    (mask : Vector Bool (cloneList counts).length) : (Vector Bool n × ℕ) × ℕ :=
  let whole := fiber replica.labels mask
  let original := core prepared.ports id whole.1.1
  let fees := sumMeasured [whole.1.2,original.1.2,4]
  ((original.1.1,fees.1),whole.2+original.2+fees.2+4)

theorem sample_value {n : ℕ} (prepared : Prepared n) (counts : Vector ℕ prepared.size)
    (replica : Replica counts) (mask : Vector Bool (cloneList counts).length) :
    (sample prepared counts replica mask).1=prepared.pullbackSampleWithCost counts replica mask := by
  simp only [sample,fiber_value,BinaryMaskProjections.fiber_value counts,prepared_core_value,
    sum_value,List.sum_cons,List.sum_nil,Nat.add_zero,Prepared.pullbackSampleWithCost,Nat.add_assoc]

private def sampleWidth {R : Type*} [Semiring R] (n m N : R) : R :=
  9*m*N+20*m+14*N+10+(20*n*m+20*n+14*m+10)+4

def sampleBudget {R : Type*} [Semiring R] (n m N : R) : R :=
  budget m N 9+budget n m 20+3*(96*(sampleWidth n m N+2)^2+4)+5

theorem sample_paid {n : ℕ} (prepared : Prepared n) (counts : Vector ℕ prepared.size)
    (replica : Replica counts) (mask : Vector Bool (cloneList counts).length) :
    (sample prepared counts replica mask).2 ≤ sampleBudget n prepared.size (cloneList counts).length := by
  let full := fiber replica.labels mask
  let original := core prepared.ports id full.1.1
  let terms := [full.1.2,original.1.2,4]
  let W := sampleWidth n prepared.size (cloneList counts).length
  have a := fiber_paid replica.labels mask
  have b := core_paid prepared.ports id full.1.1
  have total : terms.sum=W := by
    simp only [terms,full,original,W,List.sum_cons,List.sum_nil,Nat.add_zero,
      fiber_value,BinaryMaskProjections.fiber_value counts,prepared_core_value,
      fullFiberMaskWithCost_work,Prepared.pullbackMaskWithCost_work,sampleWidth]
    ring
  have fit : terms.sum.size ≤ W := total ▸ BinaryNaturalOperations.size_le_self _
  have work := sum_paid terms fit
  change (sumMeasured terms).2 ≤ 3*(96*(W+2)^2+4)+1 at work
  calc
    _ = full.2+original.2+(sumMeasured terms).2+4 := rfl
    _ ≤ budget prepared.size (cloneList counts).length 9+budget n prepared.size 20+
        (3*(96*(W+2)^2+4)+1)+4 := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a b) work) 4
    _ = _ := by
      change _ = budget prepared.size (cloneList counts).length 9+budget n prepared.size 20+
        3*(96*(W+2)^2+4)+5
      omega

theorem sampleBudget_mono {n n' m m' N N' : ℕ} (nodes : n ≤ n') (ports : m ≤ m') (entries : N ≤ N') :
    sampleBudget n m N ≤ sampleBudget n' m' N' := by
  have a := budget_mono (per := 9) ports entries
  have b := budget_mono (per := 20) nodes ports
  have c : sampleWidth n m N ≤ sampleWidth n' m' N' := by unfold sampleWidth; gcongr
  unfold sampleBudget
  gcongr

theorem sampleBudget_eval (n m N : Polynomial ℕ) (x : ℕ) :
    (sampleBudget n m N).eval x=sampleBudget (n.eval x) (m.eval x) (N.eval x) := by
  simp only [sampleBudget,sampleWidth,budget_eval,eval_add,eval_mul,eval_pow,eval_ofNat]

def weightedBudget {R : Type*} [Semiring R] (n : R) : R := budget n (3*n) 20+sampleBudget n (3*n) (4*n^2)

theorem weightedBudget_mono {n m : ℕ} (fit : n ≤ m) : weightedBudget n ≤ weightedBudget m :=
  Nat.add_le_add (budget_mono fit (by gcongr)) (sampleBudget_mono fit (by gcongr) (by gcongr))

theorem weightedBudget_eval (n : Polynomial ℕ) (x : ℕ) : (weightedBudget n).eval x=weightedBudget (n.eval x) := by
  simp only [weightedBudget,budget_eval,sampleBudget_eval,eval_add,eval_mul,eval_pow,eval_ofNat]

end DirectedFlowCutGap.AddressedProjectionPullbacks
