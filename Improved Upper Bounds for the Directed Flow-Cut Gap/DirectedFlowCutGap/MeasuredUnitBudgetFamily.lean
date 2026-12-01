import DirectedFlowCutGap.BinaryUnitBudgetQuota

/-! Build the ordered unit-budget quota list from an explicit list of arc
labels. The recorded charge covers the binary quota computations and the
emitted singleton copies. -/
namespace DirectedFlowCutGap.MeasuredUnitBudgetFamily

open BinaryArithmetic (Bits value)
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalUnitBudgetEdgeFamily (quota quotaCuts cuts)

def scan {n : ℕ} (vertices : Bits) (A : Adjacency n) (w : Weights n) :
    List (Edge n) → List (Finset (Edge n)) × ℕ
  | [] => ([],8)
  | e::rest =>
    let copies := BinaryUnitBudgetQuota.arc vertices A w e
    let after := scan vertices A w rest
    (List.replicate copies.1 {e}++after.1,copies.2+after.2+12*(copies.1+1))

def scanBudget {R : Type*} [Semiring R] (width labels returned : R) : R :=
  labels*(BinaryUnitBudgetQuota.budget width+20)+12*returned+8

theorem scan_spec {n width : ℕ} (vertices : Bits) (actual : value vertices = n)
    (A : Adjacency n) (w : Weights n) (labels : List (Edge n))
    (size : vertices.length ≤ width)
    (fit : ∀ e ∈ labels, BinaryRational.StoredBounded w[e.1.val][e.2.val] width) :
    (scan vertices A w labels).1=labels.flatMap (fun e => List.replicate (quota A w e) {e}) ∧
      (scan vertices A w labels).2 ≤ scanBudget width labels.length (scan vertices A w labels).1.length := by
  induction labels with
  | nil => simp [scan,scanBudget]
  | cons e rest ih =>
    obtain ⟨head,headPaid⟩ := BinaryUnitBudgetQuota.arc_spec vertices actual A w e size
      (fit e (List.mem_cons_self))
    obtain ⟨tail,tailPaid⟩ := ih (fun f found => fit f (List.mem_cons_of_mem _ found))
    refine ⟨by simp only [scan,List.flatMap_cons,head,tail],?_⟩
    simp only [scan,List.length_cons,List.length_append,List.length_replicate,scanBudget] at *
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
    omega

def build {n : ℕ} (vertices : Bits) (A : Adjacency n) (w : Weights n) :
    List (Finset (Edge n)) × ℕ :=
  scan vertices A w (RetainedTapeInput.allPairs n)

theorem active_spec {n width : ℕ} (vertices : Bits) (actual : value vertices = n)
    (A : Adjacency n) (w : Weights n) (hn : 0<n)
    (unit : originalTotal A w = 1) (active : RationalInstanceEdgeFactor.emptyCutAccepted A w = false)
    (size : vertices.length ≤ width)
    (fit : ∀ e : Edge n, BinaryRational.StoredBounded w[e.1.val][e.2.val] width) :
    (build vertices A w).1=cuts A w ∧
      (build vertices A w).2 ≤ scanBudget width (n*n) (2*n) := by
  obtain ⟨same,paid⟩ := scan_spec vertices actual A w (RetainedTapeInput.allPairs n) size
    (fun e _ => fit e)
  have reached : (build vertices A w).1=cuts A w := by
    simp only [build,cuts,active,Bool.false_eq_true,ite_false,quotaCuts]
    exact same
  have count : (RetainedTapeInput.allPairs n).length=n*n := by
    simp only [RetainedTapeInput.allPairs,List.length_ofFn]
  have returned : (build vertices A w).1.length ≤ 2*n := by
    rw [reached]
    exact (RationalUnitBudgetEdgeFamily.cuts_spec hn A w unit).2.1
  refine ⟨reached,?_⟩
  rw [count] at paid
  change (build vertices A w).2 ≤ scanBudget width (n*n) (build vertices A w).1.length at paid
  exact paid.trans (by unfold scanBudget; gcongr)

end DirectedFlowCutGap.MeasuredUnitBudgetFamily
