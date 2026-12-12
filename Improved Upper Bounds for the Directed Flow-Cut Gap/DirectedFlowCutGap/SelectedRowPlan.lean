import DirectedFlowCutGap.RowPreparedDraw

/-! Share the light mask between the search corridor and the paid arcs.
Charge the binary trial factor and both reads of each mask cell. -/
namespace DirectedFlowCutGap.SelectedRowPlan

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency adjacent)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (weightQ)
open RationalQuadraticCorridorGuard (lightAdjacency)
open RationalQuadraticCorridorFamily (paidArcs)
open MeasuredDirectDemandMask (table table_cell table_paid tableBudget)
open MeasuredCommonArcs (maskSupport mem_maskSupport)
open AddressedReflexiveCorridor (buildRows)

variable {n : ℕ}

def difference (A light : Adjacency n) : Adjacency n × ℕ :=
  table fun s t =>
    let original := adjacent A s t
    let excluded := adjacent light s t
    (original.1 && !excluded.1,original.2+excluded.2+3)

theorem paid (A : Adjacency n) (w : Weights n) (a : ℕ) :
    maskSupport (difference A (lightAdjacency A w a)).1 = paidArcs A w a := by
  ext e
  rw [mem_maskSupport,difference,table_cell _ e.1 e.2]
  simp only [adjacent,EncodedArrayStorage.readCallback,lightAdjacency,Vector.getElem_ofFn,
    Fin.eta,paidArcs,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases actual : A[e.1.val][e.2.val] = true <;> simp [actual,not_lt]

theorem difference_paid (A light : Adjacency n) : (difference A light).2 ≤ tableBudget n 39 :=
  table_paid _ (fun _ _ => le_rfl)

def build (A : Adjacency n) (w : Weights n) (a : ℕ) : (Adjacency n × Adjacency n) × ℕ :=
  let word := BinaryNaturalView.encode a
  let light := AddressedQuadraticLightGraph.build A w word.1
  let demand := AddressedCorridorDistanceFlags.demand A w
  let reach := AddressedReflexiveClosure.runRows light.1
  let corridor := AddressedDemandCorridorProduct.build light.1 reach.1 demand.1
  let mask := difference A light.1
  ((corridor.1,mask.1),light.2+demand.2+reach.2+corridor.2+5+word.2+mask.2+2)

theorem build_eq (A : Adjacency n) (w : Weights n) (a : ℕ) :
    (build A w a).1.1 = (buildRows A w a.bits).1 ∧
      maskSupport (build A w a).1.2 = paidArcs A w a := by
  simp only [build,BinaryNaturalView.encode_bits]
  constructor
  · rfl
  · rw [AddressedQuadraticLightGraph.build_refines,BinaryArithmetic.value_bits,paid]

def overhead {R : Type*} [Semiring R] (n : R) := 16*(n+1)^2+tableBudget n 39+2

theorem build_cost (A : Adjacency n) (w : Weights n) {a : ℕ} (le : a ≤ n) :
    (build A w a).2 ≤ (buildRows A w a.bits).2+overhead n := by
  have digits := (Nat.size_le.mpr a.lt_two_pow_self).trans le
  have word := (BinaryNaturalView.encode_paid a).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right digits 1) 2))
  simp only [build,BinaryNaturalView.encode_bits]
  let light := (AddressedQuadraticLightGraph.build A w a.bits).1
  change (buildRows A w a.bits).2 + (BinaryNaturalView.encode a).2 + (difference A light).2 + 2 ≤ _
  have bill := difference_paid A light
  unfold overhead
  omega

theorem overhead_mono {x y : ℕ} (h : x ≤ y) : overhead x ≤ overhead y := by
  unfold overhead tableBudget BinaryArrayBatch.childCeiling
  gcongr

theorem overhead_eval (p : Polynomial ℕ) (x : ℕ) :
    (overhead p).eval x = overhead (p.eval x) := by
  simp only [overhead,tableBudget,BinaryArrayBatch.childCeiling,Polynomial.eval_mul,Polynomial.eval_add,
    Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_zero]

end DirectedFlowCutGap.SelectedRowPlan
