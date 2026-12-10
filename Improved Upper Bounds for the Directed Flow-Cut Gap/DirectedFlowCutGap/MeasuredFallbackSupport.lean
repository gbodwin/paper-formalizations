import DirectedFlowCutGap.RationalInstanceEdgeFactor
import DirectedFlowCutGap.MeasuredUnitBudgetPreparation

/-! Compute the exact zero support and endpoint bound from one scan of
the stored binary numerators. Set projection and counting remain visible
host operations. -/
namespace DirectedFlowCutGap.MeasuredFallbackSupport

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalEdgeDecomposition (originalWeight)
open BinaryRational (StoredBounded)
open MeasuredUnitBudgetPreparation (arcFraction arcFraction_value arcFraction_stored)

private def inspect {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) : Edge n × Bool × Nat :=
  let measured := BinaryRational.isZero (arcFraction A w e)
  (e,measured.1,measured.2)

private theorem inspect_value {n : Nat} (A : Adjacency n) (w : Weights n) (e : Edge n) :
    (inspect A w e).2.1 = true ↔ originalWeight A w e = 0 := by
  rw [inspect,BinaryRational.isZero_decode,← RawNonnegativeRational.Code.value_eq_zero,arcFraction_value]

structure Data (n : Nat) where
  zero : Finset (Edge n)
  nonloops : Finset (Edge n)
  scalarWork : Nat

private def rows {n : Nat} (A : Adjacency n) (w : Weights n) :=
  (RetainedTapeInput.allPairs n).map (inspect A w)

private def classify {n : Nat} (records : List (Edge n × Bool × Nat)) (test : Edge n → Bool → Bool) : Finset (Edge n) :=
  ((records.filter fun record => test record.1 record.2.1).map Prod.fst).toFinset

private theorem mem_classify {n : Nat} (A : Adjacency n) (w : Weights n) (test : Edge n → Bool → Bool) (e : Edge n) :
    e ∈ classify (rows A w) test ↔ test e (inspect A w e).2.1 = true := by
  simp only [classify,rows,List.mem_toFinset,List.mem_map,List.mem_filter,RetainedTapeInput.mem_allPairs,true_and]
  constructor
  · rintro ⟨record,⟨⟨inputEdge,rfl⟩,passed⟩,rfl⟩
    exact passed
  · intro passed
    exact ⟨inspect A w e,⟨⟨e,rfl⟩,passed⟩,rfl⟩

def build {n : Nat} (A : Adjacency n) (w : Weights n) : Data n :=
  let recorded := rows A w
  ⟨classify recorded (fun _ zero => zero),classify recorded (fun e zero => decide (e.1 ≠ e.2) && !zero),
    (recorded.map fun record => record.2.2).sum⟩

theorem build_zero {n : Nat} (A : Adjacency n) (w : Weights n) :
    (build A w).zero = Finset.univ.filter (fun e => originalWeight A w e=0) := by
  ext e
  simp only [build,mem_classify,inspect_value,Finset.mem_filter,Finset.mem_univ,true_and]

theorem build_nonloops {n : Nat} (A : Adjacency n) (w : Weights n) :
    (build A w).nonloops = Finset.univ.filter (fun e => e.1 ≠ e.2 ∧ 0 < originalWeight A w e) := by
  ext e
  simp only [build,mem_classify,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,decide_eq_true_eq,
    ne_eq,inspect_value,Finset.mem_filter,Finset.mem_univ,true_and,pos_iff_ne_zero]

def Data.cap {n : Nat} (data : Data n) : Nat :=
  min (data.nonloops.image Prod.fst).card (data.nonloops.image Prod.snd).card

theorem build_cap {n : Nat} (A : Adjacency n) (w : Weights n) :
    (build A w).cap = RationalInstanceEdgeFactor.endpointCap A w := by
  rw [Data.cap,build_nonloops]
  rfl

theorem build_paid {n width : Nat} (A : Adjacency n) (w : Weights n) (positive : 1 ≤ width)
    (fit : ∀ e : Edge n, StoredBounded w[e.1.val][e.2.val] width) :
    (build A w).scalarWork ≤ n*n*(4*(width+1)) := by
  let fields := (rows A w).map (fun record => record.2.2)
  have length : fields.length=n*n := by simp [fields,rows,RetainedTapeInput.allPairs]
  have paid : ∀ x ∈ fields, x ≤ 4*(width+1) := by
    intro x present
    simp only [fields,rows,List.map_map,Function.comp_def,List.mem_map] at present
    obtain ⟨e,_,rfl⟩ := present
    exact BinaryRational.isZero_charge (arcFraction_stored A w e positive (fit e))
  have total := List.sum_le_length_nsmul _ _ paid
  rw [length,nsmul_eq_mul] at total
  exact total

end DirectedFlowCutGap.MeasuredFallbackSupport
