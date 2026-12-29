import GreedyShortcuts.ChainCoverAlmostLinear
import GreedyShortcuts.ChainCoverPackedExtractionWork

namespace GreedyShortcuts.ChainCoverFlow.SparseInput

open Finset PriceInput

private def sweepWorkBound (R : ℕ) : ℕ := 646*(R+1)*(1+Nat.log2 (2*R+1))

private theorem sweepWorkBound_almostLinear : AlmostLinearWork sweepWorkBound := by
  apply almostLinearWork_of_log_factor
  intro ε hε
  refine ⟨646, by norm_num, ?_⟩
  intro R
  have hx : (1:ℝ) ≤ (R:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg R)
  have hpow : (R:ℝ)+1 ≤ ((R:ℝ)+1)^(1+ε) := by
    nth_rw 1 [← Real.rpow_one ((R:ℝ)+1)]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  simp only [sweepWorkBound,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by positivity)

set_option maxHeartbeats 800000 in
/-- The existing measured solver wrapper returns the chains of the
counted extractor. Its dictionary and solver counters, the successful
price sweep, extraction, and relabeling charges share one almost-linear
bound. The solver work and exact returned optima are supplied. -/
theorem coverWithMeasuredSolver_almostLinear_with_sweeps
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
      ∃ slots : Vector (List (Fin p.labels.size)) k, ∃ extractWork : ℕ,
        Transport.extractRowsWithWork k rows = some (slots,extractWork) ∧
        result.1 = some ⟨k,slots.map (List.map p.label)⟩ ∧
        ((result.2.dictionaryDispatches + result.2.solverCalls + result.2.solverWork +
          (prices.vertices + prices.rows + extractWork + (k+(∑ i : Fin k, slots[i.val].length)+1)) : ℕ) : ℝ) ≤
          C*((records.length : ℝ)+1)^(1+ε) := by
  intro ε hε
  obtain ⟨A,hA,hWrapper⟩ := coverWithMeasuredSolver_almostLinear_counters solve W hW hSolve hLinear ε hε
  obtain ⟨B,hB,hSweeps⟩ := sweepWorkBound_almostLinear ε hε
  refine ⟨A+B,by positivity,?_⟩
  intro records p ell first second hp hn hCallFirst hCallSecond hFirst hSecond
  let k := min ell p.labels.size
  let R := records.length
  let prices := (recoverCounted (residualArcs k p.edges first) second).2
  let result := coverWithMeasuredSolver solve records ell
  obtain ⟨slots,work,hRun,hOut,hWork⟩ :=
    counted_extraction_of_returned_optima (prepare_sound hp) hn ell first second hFirst hSecond
  obtain ⟨_,_,hVertices,hRows⟩ :=
    counted_price_recovery_of_returned_optima (prepare_sound hp) ell first second hFirst hSecond
  have hm := strictRecords_length_le records
  have hPrice : prices.vertices+prices.rows ≤ 34*(R+1) := by
    change prices.vertices ≤ _ at hVertices
    change prices.rows ≤ _ at hRows
    dsimp only [R]
    omega
  have hPriceLog : prices.vertices+prices.rows ≤ 34*(R+1)*(1+Nat.log2 (2*R+1)) :=
    hPrice.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hSum : prices.vertices+prices.rows+work+(k+(∑ i : Fin k, slots[i.val].length)+1) ≤ sweepWorkBound R := by
    unfold sweepWorkBound
    have hRight : 34*(R+1)*(1+Nat.log2 (2*R+1))+612*(R+1)*(1+Nat.log2 (2*R+1)) =
        646*(R+1)*(1+Nat.log2 (2*R+1)) := by ring
    change work+(k+(∑ i : Fin k, slots[i.val].length)+1) ≤ 612*(R+1)*(1+Nat.log2 (2*R+1)) at hWork
    omega
  refine ⟨slots,work,hRun,?_,?_⟩
  · change result.1 = _
    rw [coverWithMeasuredSolver_fst,
      coverWithSolver_of_responses _ hp ell (fun _ => hCallFirst) (fun _ => hCallSecond)]
    exact hOut
  · let wrapper := result.2.dictionaryDispatches+result.2.solverCalls+result.2.solverWork
    let sweeps := prices.vertices+prices.rows+work+(k+(∑ i : Fin k, slots[i.val].length)+1)
    change ((wrapper+sweeps : ℕ) : ℝ) ≤ (A+B)*((R : ℝ)+1)^(1+ε)
    rw [Nat.cast_add,add_mul]
    exact add_le_add (hWrapper records ell) ((by exact_mod_cast hSum : (sweeps : ℝ) ≤ (sweepWorkBound R : ℝ)).trans (hSweeps R))

end GreedyShortcuts.ChainCoverFlow.SparseInput
