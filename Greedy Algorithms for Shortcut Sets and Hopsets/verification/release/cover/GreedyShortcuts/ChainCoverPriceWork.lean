import GreedyShortcuts.ChainCoverPackedSolver
import GreedyShortcuts.ChainCoverSolverResources

/-! Resource bounds for the actual price sweep after both packed solves. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open PriceInput

set_option maxHeartbeats 800000 in
/-- The two exact responses suffice both for certificate acceptance
and for a linear visit count for the literal price-recovery sweep. -/
theorem counted_price_recovery_of_returned_optima {p : Prepared}
    {records : List (ℕ × ℕ)} (hp : p.Matches records)
    (ell : ℕ) (first second : List ℕ)
    (hFirst : (preparedSplitRequest p ell).ReturnedOptimum first)
    (hSecond : (preparedPriceRequest p ell first).ReturnedOptimum second) :
    let k := min ell p.labels.size
    let residual := residualArcs k p.edges first
    let counted := recoverCounted residual second
    let m := (strictRecords records).length
    counted.1 = recover residual second ∧
      SparseCertificate.checkPacked k k counted.1 p.edges first = true ∧
      counted.2.vertices ≤ 8*m+2 ∧ counted.2.rows ≤ 26*m+2 := by
  dsimp only
  have hEdge (u v : Fin p.labels.size) : (u,v) ∈ p.edges ↔ u ≠ v ∧ p.graph u v :=
    ⟨fun h => ⟨ne_of_lt (hp.forward u v h),h⟩,And.right⟩
  obtain ⟨hVertex,hSplit,_,_,_⟩ := preparedRequests_resource_bounds hp ell first
  have hRows := residualArcs_length (min ell p.labels.size) p.edges first
  have hSize : (residualArcs (min ell p.labels.size) p.edges first).length ≤
      26*(strictRecords records).length+2 := by
    change _ ≤ 2*(arcs (min ell p.labels.size) (List.finRange p.labels.size) p.edges).length at hRows
    have hlen : (preparedSplitRequest p ell).arcs.length =
        (arcs (min ell p.labels.size) (List.finRange p.labels.size) p.edges).length := by
      simp only [preparedSplitRequest,List.length_map]
    rw [← hlen] at hRows
    omega
  obtain ⟨f,hf,rfl⟩ := splitRequest_returned_optimum hp ell first hFirst
  obtain ⟨g,hg,rfl⟩ := priceRequest_returned_optimum hp ell f second hSecond
  obtain ⟨hAccept,hVisits,hRead⟩ :=
    recoverCounted_of_optima (Prepared.acyclic hp) f hf g hg p.edges hp.nodup hEdge
  exact ⟨recoverCounted_fst _ _,hAccept,hVisits.trans hVertex,hRead.trans hSize⟩

end GreedyShortcuts.ChainCoverFlow.SparseInput
