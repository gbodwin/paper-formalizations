import PreparedCoverWork

/- Local projection. The cited solver is a theorem parameter throughout. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open WordRAM WordCodec PriceInput

/-- Under the cited theorem, a compiled upstream solver satisfies the interface used by
the native WordRAM cover host. -/
theorem givenSolver_satisfies_cover_contract (hFlow : MinCostFlow.MinCostFlowStatement) : Nonempty WordRAMCostedSolver :=
  measure_packedSolver_of_wordRAM hFlow

/-- Instantiate the actual two-query prepared host with the pinned
solver theorem and its verified execution costs. -/
theorem givenPreparedCoverHost_almostLinear (hFlow : MinCostFlow.MinCostFlowStatement) :
    ∃ (solver : WordRAMCostedSolver) (W : ℕ → ℕ), AlmostLinearWork W ∧ ∀ {records : List (ℕ × ℕ)} {p : Prepared}
      (_hp : p.Matches records) (ell b : ℕ) {mags tape dest pos : ℕ} {mem : ℕ → ℕ},
      let q := preparedSplitRequest p ell
      let I := q.externalInstance
      ListAt mem mags (inputMagnitudes I) → ListAt mem tape (fieldsInput (requestFields I)) →
      mags+(inputMagnitudes I).length ≤ dest → tape+3*(requestFields I).length ≤ dest →
      ZeroFrom mem dest → dest ≤ 2^b → 216*(q.arcs.length+1)^2 < 2^b →
      solver.wordConstant*(2*Nat.log 2 (3*(q.arcs.length+1))+8) ≤ b →
      ∃ (first second : List ℕ) (finish : State) (next firstDecoded secondDecoded cost : ℕ),
        q.ReturnedOptimum first ∧ (preparedPriceRequest p ell first).ReturnedOptimum second ∧
        Runs (b+3) (preparedCoverProgram solver.program solver.wordConstant) (fun _ => false)
          (preparedCoverLayout solver).body (startState [mags,tape,(requestFields I).length,dest] mem pos)
          (.returned next) finish cost ∧
        ListAt finish.mem firstDecoded first ∧ ListAt finish.mem secondDecoded second ∧
        firstDecoded+first.length ≤ secondDecoded ∧ ZeroFrom finish.mem next ∧
        (∀ i < dest, finish.mem i = mem i) ∧ cost ≤ W records.length := by
  obtain ⟨solver⟩ := givenSolver_satisfies_cover_contract hFlow
  exact ⟨solver,solver.preparedCover_almostLinear⟩

#print axioms givenSolver_satisfies_cover_contract
#print axioms givenPreparedCoverHost_almostLinear

end GreedyShortcuts.ChainCoverFlow.SparseInput
