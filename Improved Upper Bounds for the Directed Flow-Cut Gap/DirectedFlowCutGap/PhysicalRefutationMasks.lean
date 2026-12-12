import DirectedFlowCutGap.PhysicalCertificateMaskReads

/-! Reuse addressed copies of the required and allowed predecessor masks.
A point update reads unchanged entries from the prior cache. -/
namespace DirectedFlowCutGap.PhysicalRefutationMasks

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency adjacent)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open PhysicalCertificateMaskReads (CachedMask lookupBudget supportPrepareBudget prepareSupports readSupport)
open EncodedRoundingInput (arrayBound tabulate tabulate_get tabulate_bound)
open MeasuredDirectDemandMask (table tableBudget labelEq comparisonCap)

private def flatten {n : Nat} (matrix : Adjacency n) : Mask n × Nat :=
  tabulate fun i =>
    let edge := (finProdFinEquiv : Edge n ≃ Fin (n*n)).symm i
    adjacent matrix edge.1 edge.2

private theorem flatten_at {n : Nat} (matrix : Adjacency n) (e : Edge n) :
    (StoredCorridorCutMask.read (flatten matrix).1 e).1 = matrix[e.1.val][e.2.val] := by
  change (flatten matrix).1[(finProdFinEquiv e).val] = _
  rw [flatten,tabulate_get _ (finProdFinEquiv e)]
  simp only [Equiv.symm_apply_apply,adjacent,EncodedArrayStorage.readCallback]

private theorem flatten_paid {n : Nat} (matrix : Adjacency n) :
    (flatten matrix).2 ≤ n*n*18+arrayBound (n*n) :=
  tabulate_bound _ 18 (fun _ => by simp [adjacent,EncodedArrayStorage.readCallback])

def prepare {n : Nat} (matrix : Adjacency n) (source : Bits) : Vector CachedMask 1 × Nat :=
  let flat := flatten matrix
  let setup := prepareSupports (fun _ : Fin 1 => flat.1) source
  (setup.1,flat.2+setup.2+4)

def prepBudget (n : Nat) : Nat := n*n*18+arrayBound (n*n)+supportPrepareBudget n 1+4

theorem prepare_paid {n : Nat} (matrix : Adjacency n) (source : Bits) :
    (prepare matrix source).2 ≤ prepBudget n :=
  Nat.add_le_add_right (Nat.add_le_add (flatten_paid matrix)
    (PhysicalCertificateMaskReads.prepareSupports_paid (fun _ : Fin 1 => (flatten matrix).1) source)) 4

def read {n : Nat} (ready : Vector CachedMask 1) (e : Edge n) : Bool × Nat :=
  readSupport ready (0 : Fin 1) e

def readBudget (n : Nat) : Nat := lookupBudget n 1+4

theorem read_spec {n : Nat} (matrix : Adjacency n) (source : Bits) (e : Edge n) :
    (read (prepare matrix source).1 e).1 = matrix[e.1.val][e.2.val] ∧
      (read (prepare matrix source).1 e).2 ≤ readBudget n := by
  obtain ⟨same,paid⟩ := PhysicalCertificateMaskReads.readSupport_spec
    (fun _ : Fin 1 => (flatten matrix).1) source (0 : Fin 1) e
  exact ⟨same.trans (flatten_at matrix e),paid⟩

def reshape {n : Nat} (ready : Vector CachedMask 1) : Adjacency n × Nat :=
  table fun u v => read ready (u,v)

theorem reshape_spec {n : Nat} (matrix : Adjacency n) (source : Bits) :
    (reshape (n := n) (prepare matrix source).1).1 = matrix ∧
      (reshape (n := n) (prepare matrix source).1).2 ≤ tableBudget n (readBudget n) := by
  have fee : ∀ u v : Fin n, (read (prepare matrix source).1 (u,v)).2 ≤ readBudget n :=
    fun u v => (read_spec matrix source (u,v)).2
  constructor
  · apply Vector.ext
    intro u hu
    apply Vector.ext
    intro v hv
    change (table fun a b : Fin n => read (prepare matrix source).1 (a,b)).1[u][v] = _
    rw [MeasuredDirectDemandMask.table_cell _ ⟨u,hu⟩ ⟨v,hv⟩]
    exact (read_spec matrix source (⟨u,hu⟩,⟨v,hv⟩)).1
  · exact MeasuredDirectDemandMask.table_paid _ fee

def edit {n : Nat} (ready : Vector CachedMask 1) (e : Edge n) (bit : Bool) : Adjacency n × Nat :=
  table fun u v =>
    let row := labelEq e.1 u
    let column := labelEq e.2 v
    if row.1 && column.1 then (bit,row.2+column.2+2)
    else
      let old := read ready (u,v)
      (old.1,row.2+column.2+old.2+2)

def editBudget (n : Nat) : Nat := tableBudget n (2*comparisonCap n+readBudget n+2)

theorem edit_at {n : Nat} (matrix : Adjacency n) (source : Bits) (e : Edge n)
    (bit : Bool) (u v : Fin n) :
    (edit (prepare matrix source).1 e bit).1[u.val][v.val] =
      if (u,v) = e then bit else matrix[u.val][v.val] := by
  rw [edit,MeasuredDirectDemandMask.table_cell]
  have actual := (read_spec matrix source (u,v)).1
  by_cases same : (u,v) = e
  · cases same
    simp [MeasuredDirectDemandMask.labelEq_value]
  · have differs : ¬ (e.1 = u ∧ e.2 = v) := fun both => same (Prod.ext both.1.symm both.2.symm)
    simp [MeasuredDirectDemandMask.labelEq_value,same,differs,actual]

theorem edit_paid {n : Nat} (matrix : Adjacency n) (source : Bits) (e : Edge n) (bit : Bool) :
    (edit (prepare matrix source).1 e bit).2 ≤ editBudget n := by
  apply MeasuredDirectDemandMask.table_paid
  intro u v
  have row := MeasuredDirectDemandMask.labelEq_paid e.1 u
  have column := MeasuredDirectDemandMask.labelEq_paid e.2 v
  have old := (read_spec matrix source (u,v)).2
  dsimp only
  split <;> omega


private def arrayCost {R : Type*} [Semiring R] (count : R) : R := count^2+15*count+2

def prepCost {R : Type*} [Semiring R] (n : R) : R :=
  let slots := n*n
  let width := slots+1
  let heap := AddressedVectorSetup.heapBudget slots width 1
  let flagPrep := slots*10+arrayCost slots+AddressedVectorSetup.packBudget slots width 1+4
  slots*18+arrayCost slots+(1*(flagPrep+PhysicalCertificateMaskReads.cacheCost heap+4)+arrayCost 1)+4

def readCost {R : Type*} [Semiring R] (n : R) : R :=
  let slots := n*n
  let width := slots+1
  let heap := AddressedVectorSetup.heapBudget slots width 1
  (1*(PhysicalCertificateMaskReads.checkedEdgeIndexCost n+3)+2)+
    1*(AddressedVectorRead.budget heap width+8)+8+4

theorem prepCost_nat (n : Nat) : prepCost n = prepBudget n := rfl
theorem readCost_nat (n : Nat) : readCost n = readBudget n := rfl

theorem prepCost_eval (n : Polynomial Nat) (span : Nat) :
    (prepCost n).eval span = prepCost (n.eval span) := by
  simp [prepCost,arrayCost,AddressedVectorSetup.heapBudget,AddressedVectorSetup.packBudget,
    AddressedVectorRead.keyBudget,PhysicalCertificateMaskReads.cacheCost]

theorem readCost_eval (n : Polynomial Nat) (span : Nat) :
    (readCost n).eval span = readCost (n.eval span) := by
  simp [readCost,AddressedVectorSetup.heapBudget,AddressedVectorRead.budget_eval,
    PhysicalCertificateMaskReads.checkedEdgeIndexCost_eval]

theorem prepCost_mono {n cap : Nat} (dims : n ≤ cap) :
    prepCost n ≤ prepCost cap := by
  unfold prepCost arrayCost AddressedVectorSetup.heapBudget AddressedVectorSetup.packBudget
    AddressedVectorRead.keyBudget PhysicalCertificateMaskReads.cacheCost
  dsimp only [AddressedVectorSetup.heapBudget,AddressedVectorRead.keyBudget]
  gcongr

theorem readCost_mono {n cap : Nat} (dims : n ≤ cap) :
    readCost n ≤ readCost cap := by
  have addr := PhysicalCertificateMaskReads.checkedEdgeIndexCost_mono dims
  unfold readCost AddressedVectorSetup.heapBudget AddressedVectorRead.budget AddressedVectorRead.keyBudget
  dsimp only [AddressedVectorSetup.heapBudget,AddressedVectorRead.keyBudget]
  gcongr

end DirectedFlowCutGap.PhysicalRefutationMasks
