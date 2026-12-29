import ExternalWorkBound
import CodecWordBounds
import GreedyShortcuts.ChainCoverRequestPackingWork

/-! Conditional correctness and modeled work of the cover wrapper
with the exact packed responses supplied by the pinned RAM theorem. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open PriceInput DirectedPaths

/-- Bound the volume of words entering and leaving a realized solver
call on either type of feasible packed request. -/
theorem WordRAMCostedSolver.io_words (solver : WordRAMCostedSolver) {n : ℕ} (q : Request n)
    (hN : n ≤ q.arcs.length+1) (hData : q.DataBound (q.arcs.length+1) 1)
    (hFeas : ∃ amounts : q.Amounts, q.RowsFeasible amounts) :
    ∃ out,
      let I := q.externalInstance
      WordRAM.RunsTo (WordRAM.wordSize solver.wordConstant I.encode) solver.program I.encode
        (fun _ => false) out (solver.solve q).2 ∧
      (solver.solve q).1 = q.readExternalAnswer out ∧
      I.encode.length+out.length ≤ 16*q.arcs.length+7 := by
  obtain ⟨out,hRun,hValid,hDecode,_⟩ := solver.realization q
  exact ⟨out,hRun,hDecode,by
    have hInput := q.externalInput_words hData
    have hOutput := q.externalOutput_words hData hFeas hValid
    omega⟩

private theorem exact_requests (solve : {n : ℕ} → Request n → Option (List ℕ) × ℕ)
    (hExact : ExactPackedResponses (fun q => (solve q).1))
    {records : List (ℕ × ℕ)} {p : Prepared} (hp : p.Matches records) (ell : ℕ) :
    ∃ first second,
      (solve (preparedSplitRequest p ell)).1 = some first ∧
      (solve (preparedPriceRequest p ell first)).1 = some second ∧
      (preparedSplitRequest p ell).ReturnedOptimum first ∧
      (preparedPriceRequest p ell first).ReturnedOptimum second := by
  let firstRequest := preparedSplitRequest p ell
  obtain ⟨first,hFirst,hFirstOpt⟩ := hExact firstRequest (splitRequest_has_feasible_rows hp ell)
  obtain ⟨f,_,hFirstFormat⟩ := splitRequest_returned_optimum hp ell first hFirstOpt
  let rs := residualArcs (min ell p.labels.size) p.edges first
  let secondRequest := preparedPriceRequest p ell first
  have hEdge (u v : Fin p.labels.size) : (u,v) ∈ p.edges ↔ u ≠ v ∧ p.graph u v :=
    ⟨fun h => ⟨ne_of_lt (hp.forward u v h),h⟩,And.right⟩
  have hNodup : (rs.map fun a => (a.tail,a.head)).Nodup := by
    dsimp only [rs]
    rw [hFirstFormat]
    exact residualArcs_endpoints_nodup (Prepared.acyclic hp) f p.edges hp.nodup hEdge
  let direct : FlowPriceTransport.Flow (AuxiliaryModel.edge rs) := {
    amount := fun _ _ => 0
    start := fun _ => 1
    allowed := fun _ _ h => (Nat.not_lt_zero _ h).elim
    amount_le := fun _ _ => Nat.zero_le _
    start_le := fun v => by rw [Fintype.card_fin]; have := v.isLt; omega
    balance := fun _ => by simp }
  have hInjective := AuxiliaryModel.endpoints_injective rs hNodup
  have hSecondFeas : ∃ amounts : secondRequest.Amounts, secondRequest.RowsFeasible amounts :=
    ⟨_,(AuxiliaryModel.request rs).rowsFeasible_of_matrix hInjective
      (AuxiliaryModel.matrixOfFlow_feasible hInjective direct)⟩
  obtain ⟨second,hSecond,hSecondOpt⟩ := hExact secondRequest hSecondFeas
  exact ⟨first,second,hFirst,hSecond,hFirstOpt,hSecondOpt⟩

/-- The two modeled solver execution costs can be composed with all of
the existing counted wrapper work and the accepted extraction. This
uses the exact solver theorem as an explicit imported-interface premise. -/
theorem cover_modeled_bound_of_wordRAM (hSource : MinCostFlow.MinCostFlowStatement) :
    ∃ solver : WordRAMCostedSolver,
      let solve := @solver.solve
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (records : List (ℕ × ℕ)) (p : Prepared) (ell : ℕ),
        prepare records = some p → p.labels.size ≠ 0 →
        ∃ first second, (solve (preparedSplitRequest p ell)).1 = some first ∧
          (solve (preparedPriceRequest p ell first)).1 = some second ∧
          (preparedSplitRequest p ell).ReturnedOptimum first ∧
          (preparedPriceRequest p ell first).ReturnedOptimum second ∧
          let k := min ell p.labels.size
          let rows := (arcs k (List.finRange p.labels.size) p.edges).zipWith SparseCertificate.Row.mk first
          let result := coverWithMeasuredSolver solve records ell
          let prices := (recoverCounted (residualArcs k p.edges first) second).2
          let check := recoveredCertificateWithVisits p ell first second
          ∃ slots : Vector (List (Fin p.labels.size)) k, ∃ extractWork : ℕ,
            Transport.extractRowsWithWork k rows = some (slots,extractWork) ∧
            result.1 = some ⟨k,slots.map (List.map p.label)⟩ ∧ check.1 = true ∧
            (((result.2.dictionaryDispatches + result.2.solverCalls + result.2.solverWork +
              (prices.vertices + prices.rows + extractWork + (k+(∑ i : Fin k, slots[i.val].length)+1))) +
              (preparationTopologicalVisits records + check.2) +
              coverLayoutVisits records p ell first second : ℕ) : ℝ) ≤
              C*((records.length : ℝ)+1)^(1+ε) := by
  obtain ⟨solver⟩ := measure_packedSolver_of_wordRAM hSource
  obtain ⟨W,hM,hAL,hWork⟩ := solver.almostLinear_work
  refine ⟨solver,?_⟩
  intro solve ε hε
  obtain ⟨C,hC,hBudget⟩ := coverWithMeasuredSolver_almostLinear_with_layout_visits
    solve W hM hWork hAL ε hε
  refine ⟨C,hC,?_⟩
  intro records p ell hp hn
  obtain ⟨first,second,hFirst,hSecond,hFirstOpt,hSecondOpt⟩ :=
    exact_requests solve solver.exactResponses (prepare_sound hp) ell
  exact ⟨first,second,hFirst,hSecond,hFirstOpt,hSecondOpt,
    hBudget records p ell first second hp hn hFirst hSecond hFirstOpt hSecondOpt⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
