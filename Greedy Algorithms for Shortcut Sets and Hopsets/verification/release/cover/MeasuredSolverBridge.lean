import PackedRequestBridge
import MinCostFlow.Statement.Main
import GreedyShortcuts.ChainCoverPackedSolver

/-! A conditional interface proof for the two exact solver calls.
The solver step counter is the cost of an actual run in the cited proof's
word RAM. This does not compile the cover wrapper to that machine. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open PriceInput Filter Topology

/-- One deterministic RAM program and the exact packed callback and
costs realized by its executions. -/
structure WordRAMCostedSolver where
  solve : {n : ℕ} → Request n → Option (List ℕ) × ℕ
  program : WordRAM.Program
  wordConstant : ℕ
  timeConstant : ℝ
  exponent : ℕ → ℝ
  deterministic : program.IsDeterministic
  exponent_tendsto : Tendsto exponent atTop (𝓝 0)
  exactResponses : ExactPackedResponses (fun q => (solve q).1)
  realization : ∀ {n} (q : Request n), ∃ out,
    let I := q.externalInstance
    WordRAM.RunsTo (WordRAM.wordSize wordConstant I.encode) program I.encode (fun _ => false)
      out (solve q).2 ∧ I.IsCorrectAnswer out ∧ (solve q).1 = q.readExternalAnswer out ∧
    ((solve q).2 : ℝ) ≤ MinCostFlow.timeBound timeConstant exponent I

/-- From one word-RAM solver satisfying the pinned external theorem,
obtain exact callbacks with the same modeled step counts. The
existential callback records the specified program's answers. -/
theorem measure_packedSolver_of_wordRAM (hSource : MinCostFlow.MinCostFlowStatement) :
    Nonempty WordRAMCostedSolver := by
  obtain ⟨P,wordConstant,K,ε,hDet,hLimit,hSolve⟩ := hSource
  choose output steps hRun hCorrect hBudget using
    fun (I : MinCostFlow.Instance) (hI : I.IsValid) => hSolve I hI (fun _ => false)
  let solve {n : ℕ} (q : Request n) : Option (List ℕ) × ℕ :=
    (q.readExternalAnswer (output q.externalInstance q.externalInstance_valid),
      steps q.externalInstance q.externalInstance_valid)
  refine ⟨⟨@solve,P,wordConstant,K,ε,hDet,hLimit,?_,?_⟩⟩
  · intro n q hFeasible
    exact q.read_external_correctAnswer hFeasible (hCorrect q.externalInstance q.externalInstance_valid)
  · intro n q
    exact ⟨output q.externalInstance q.externalInstance_valid,
      hRun q.externalInstance q.externalInstance_valid,hCorrect q.externalInstance q.externalInstance_valid,
      rfl,hBudget q.externalInstance q.externalInstance_valid⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
