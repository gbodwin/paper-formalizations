import GreedyShortcuts.ChainCoverCombinedWork

/-! Structural visits for topological preparation and the accepted
certificate, combined with the existing measured cover bound. -/
namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open Finset PriceInput

/-- Count the worklist used after the first edge encoding in `prepare`. -/
def preparationTopologicalVisits (records : List (ℕ × ℕ)) : ℕ :=
  let strict := strictRecords records
  let base := LabelTable.ofEdges strict
  (Topological.orderWithVisits (base.boundedEdges strict)).2

theorem preparationTopologicalVisits_budget (records : List (ℕ × ℕ)) :
    preparationTopologicalVisits records ≤ 21*(strictRecords records).length+12 := by
  let strict := strictRecords records
  let base := LabelTable.ofEdges strict
  have hSize : base.vertices.size ≤ 2*strict.length := LabelTable.ofEdges_size_le strict
  have hEdges : (base.boundedEdges strict).length ≤ strict.length := List.length_filterMap_le _ _
  have hVisit := (Topological.orderWithVisits_spec (base.boundedEdges strict)).2
  change (Topological.orderWithVisits (base.boundedEdges strict)).2 ≤ 21*strict.length+12
  exact hVisit.trans (by omega)

/-- Count the literal verification of the first optimum against the
recovered prices in the successful `coverFromFlows` branch. -/
def recoveredCertificateWithVisits (p : Prepared) (ell : ℕ) (first second : List ℕ) : Bool × ℕ :=
  let k := min ell p.labels.size
  let support := residualArcs k p.edges first
  SparseCertificate.checkPackedWithVisits k k (recover support second) p.edges first

theorem recoveredCertificateWithVisits_of_optima {p : Prepared} {records : List (ℕ × ℕ)}
    (hp : p.Matches records) (ell : ℕ) (first second : List ℕ)
    (hFirst : (preparedSplitRequest p ell).ReturnedOptimum first)
    (hSecond : (preparedPriceRequest p ell first).ReturnedOptimum second) :
    (recoveredCertificateWithVisits p ell first second).1 = true ∧
      (recoveredCertificateWithVisits p ell first second).2 ≤ 89*(strictRecords records).length+20 := by
  let k := min ell p.labels.size
  let support := residualArcs k p.edges first
  obtain ⟨hPrices,hAccept,_,_⟩ := counted_price_recovery_of_returned_optima hp ell first second hFirst hSecond
  change (recoverCounted support second).1 = recover support second at hPrices
  change SparseCertificate.checkPacked k k (recoverCounted support second).1 p.edges first = true at hAccept
  rw [hPrices] at hAccept
  exact ⟨(SparseCertificate.checkPackedWithVisits_spec k k _ p.edges first).1.trans hAccept,
    SparseCertificate.checkPackedWithVisits_accepted_budget k k _ p.edges first hp.size_le
      hp.edges_length_eq.le hAccept⟩

set_option maxHeartbeats 800000 in
/-- Add the actual worklist and accepted checker visits to the quantified
almost-linear bound. Word costs and the solver work contract stay explicit. -/
theorem coverWithMeasuredSolver_almostLinear_with_control_visits
    (solve : {n : ℕ} → Request n → Option (List ℕ) × ℕ)
    (W : ℕ → ℕ) (hW : Monotone W)
    (hSolve : ∀ {n} (q : Request n), n ≤ q.arcs.length+1 → q.DataBound (q.arcs.length+1) 1 →
      (solve q).2 ≤ W q.arcs.length) (hLinear : AlmostLinearWork W) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (records : List (ℕ × ℕ)) (p : Prepared)
      (ell : ℕ) (first second : List ℕ),
      prepare records = some p → p.labels.size ≠ 0 →
      (solve (preparedSplitRequest p ell)).1 = some first →
      (solve (preparedPriceRequest p ell first)).1 = some second →
      (preparedSplitRequest p ell).ReturnedOptimum first →
      (preparedPriceRequest p ell first).ReturnedOptimum second →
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
          (preparationTopologicalVisits records + check.2) : ℕ) : ℝ) ≤
          C*((records.length : ℝ)+1)^(1+ε) := by
  intro ε hε
  obtain ⟨C,hC,hWork⟩ := coverWithMeasuredSolver_almostLinear_with_sweeps solve W hW hSolve hLinear ε hε
  refine ⟨C+110,by positivity,?_⟩
  intro records p ell first second hp hn hCallFirst hCallSecond hFirst hSecond
  obtain ⟨slots,work,hRun,hOut,hOther⟩ :=
    hWork records p ell first second hp hn hCallFirst hCallSecond hFirst hSecond
  obtain ⟨hCheck,hCert⟩ := recoveredCertificateWithVisits_of_optima (prepare_sound hp) ell first second hFirst hSecond
  have hTopo := preparationTopologicalVisits_budget records
  have hStrict := strictRecords_length_le records
  have hNew : preparationTopologicalVisits records + (recoveredCertificateWithVisits p ell first second).2 ≤
      110*(records.length+1) := by omega
  have hNewReal :
      ((preparationTopologicalVisits records + (recoveredCertificateWithVisits p ell first second).2 : ℕ) : ℝ) ≤
        110*((records.length : ℝ)+1) := by exact_mod_cast hNew
  have hx : 1 ≤ (records.length : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hScale : (records.length : ℝ)+1 ≤ ((records.length : ℝ)+1)^(1+ε) := by
    nth_rw 1 [← Real.rpow_one ((records.length : ℝ)+1)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  refine ⟨slots,work,hRun,hOut,hCheck,?_⟩
  rw [Nat.cast_add,add_mul]
  exact add_le_add hOther (hNewReal.trans (mul_le_mul_of_nonneg_left hScale (by norm_num)))

end GreedyShortcuts.ChainCoverFlow.SparseInput
