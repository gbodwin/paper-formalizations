import OnlineReachabilityPreservers.HalfSixShiftedReflectionAsymmetricBandExchange
import OnlineReachabilityPreservers.HalfSixShiftedReflectionCycleAsymmetricLower

namespace OnlineReachabilityPreservers.PaddedReflectionCycle

open Finset
open scoped BigOperators Classical

private theorem paddedCycle_rankForward_fit (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (h t : ℕ) (alt : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2)
    (e : Fin 4) (a b : Fin 16) (ab : a < b) :
    let i := (cycleEdges e).1
    let j := (cycleEdges e).2
    halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s (fun _ => h) (fun _ => t)
      (i, j, cycleLabel e a, cycleLabel e b) ↔ asymmetricThresholdFits 10 h t (cycleTailResidue o e) :=
  cycleLabel_forward_fits_iff o s (fun _ => h) (fun _ => t) e a b ab (alt e)

private theorem paddedCycle_rankBackward_fit (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (h t : ℕ) (alt : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2)
    (e : Fin 4) (a b : Fin 16) (ab : a < b) :
    let i := (cycleEdges e).1
    let j := (cycleEdges e).2
    halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s (fun _ => h) (fun _ => t)
      (j, i, cycleLabel e b, cycleLabel e a) ↔ asymmetricThresholdFits 10 h t (cycleTailResidue o e) :=
  cycleLabel_backward_fits_iff o s (fun _ => h) (fun _ => t) e a b ab (alt e)

private theorem paddedCycle_sourceAsymmetricDebit_eq (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (i : Fin 4) (h t : ℕ) (alt : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2) :
    let Q := fun e => asymmetricThresholdFits 10 h t (cycleTailResidue o e)
    halfSixSourceDebitAtAsymmetricWidths paddedCycleRows o s i (h,t) =
      min (min 10 (h+t) * (paddedCycleRows i).length) (cycleSelectedEdgeDebit o s i Q) +
        cycleSelectedEdgeDebit o s i (fun e => ¬Q e) := by
  let P := halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s (fun _ => h) (fun _ => t)
  let Q (e : Fin 4) := asymmetricThresholdFits 10 h t (cycleTailResidue o e)
  let cases := halfSixSignedOppositeCases paddedCycleRows
  let cost (z : Fin 4 × Fin 4 × Fin 69 × Fin 69) :=
    halfSixSignedOppositePairDebitOn paddedCycleRows o s {z}
  change min (min 10 (h+t) * (paddedCycleRows i).length)
    (∑ z ∈ cases.filter (fun z => z.1 = i ∧ P z), cost z) +
    (∑ z ∈ cases.filter (fun z => z.1 = i ∧ ¬P z), cost z) = _
  dsimp only [cases, cost, P]
  rw [paddedCycleCase_charge_sum_of_edge_property o s i _ Q
    (paddedCycle_rankForward_fit o s h t alt) (paddedCycle_rankBackward_fit o s h t alt)]
  apply congrArg (min (min 10 (h+t) * (paddedCycleRows i).length) (cycleSelectedEdgeDebit o s i Q) + ·)
  refine Eq.trans ?_ (paddedCycleCase_charge_sum_of_edge_property o s i (fun z => ¬P z)
    (fun e => ¬Q e) (fun e a b ab => not_congr (paddedCycle_rankForward_fit o s h t alt e a b ab))
    (fun e a b ab => not_congr (paddedCycle_rankBackward_fit o s h t alt e a b ab)))
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [mem_filter, P]

private theorem cycleBlockDebit_ge_width_price (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (alt : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2) (i e : Fin 4) :
    (paddedCycleRows i).length * min (cycleTailResidue o e) (10-cycleTailResidue o e) ≤
      cycleBlockDebit o s e := by
  have row : ∀ i : Fin 4, (paddedCycleRows i).length ≤ 37 := by decide +kernel
  have residue (q : Fin 10) :
      37 * min ((10-q.val)%10) (10-((10-q.val)%10)) ≤ cycleEdgeCharge q.val := by
    revert q
    decide +kernel
  rw [cycleBlockDebit_eq_cycleEdgeCharge o s e (alt e)]
  refine (Nat.mul_le_mul_right _ (row i)).trans ?_
  exact residue ⟨cycleResidue o e, Nat.mod_lt _ (by decide)⟩

/-- For an alternating profile on the padded cycle, buying bands that
fit all comparisons costs no more than the optimized mix of bands
and individual marks at the prescribed widths. -/
theorem paddedCycle_exists_full_asymmetricBand_le_sourceDebit
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (h t : Fin 4 → ℕ)
    (alt : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2) :
    ∃ head tail : Fin 4 → ℕ,
      (∀ z ∈ halfSixSignedOppositeCases paddedCycleRows,
        halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s head tail z) ∧
      halfSixAsymmetricBandRepairDebit paddedCycleRows o s head tail 0 (fun _ => True) ≤
        ∑ i, halfSixSourceDebitAtAsymmetricWidths paddedCycleRows o s i (h i,t i) := by
  have localWidth (i : Fin 4) :
      ∃ head tail,
        asymmetricThresholdFits 10 head tail (cycleTailResidue o (sourceEdges i).1) ∧
        asymmetricThresholdFits 10 head tail (cycleTailResidue o (sourceEdges i).2) ∧
        min 10 (head+tail) * (paddedCycleRows i).length ≤
          halfSixSourceDebitAtAsymmetricWidths paddedCycleRows o s i (h i,t i) := by
    rw [paddedCycle_sourceAsymmetricDebit_eq o s i (h i) (t i) alt]
    simp only [cycleSelectedEdgeDebit_eq_two]
    obtain ⟨head,tail,fitLeft,fitRight,fee⟩ := exists_fullAsymmetricBand_le_twoCaseDebit (head := h i) (tail := t i)
      (cycleBlockDebit_ge_width_price o s alt i (sourceEdges i).1)
      (cycleBlockDebit_ge_width_price o s alt i (sourceEdges i).2)
    refine ⟨head,tail,fitLeft,fitRight,?_⟩
    by_cases left : asymmetricThresholdFits 10 (h i) (t i) (cycleTailResidue o (sourceEdges i).1) <;>
      by_cases right : asymmetricThresholdFits 10 (h i) (t i) (cycleTailResidue o (sourceEdges i).2) <;>
        simpa [left,right] using fee
  choose head tail fitLeft fitRight payment using localWidth
  refine ⟨head,tail,(paddedCycle_allAsymmetricFits_iff o s head tail alt).mpr ?_,?_⟩
  · intro e
    fin_cases e
    · exact ⟨fitLeft 0,fitLeft 1⟩
    · exact ⟨fitRight 0,fitLeft 3⟩
    · exact ⟨fitRight 1,fitLeft 2⟩
    · exact ⟨fitRight 2,fitRight 3⟩
  · rw [paddedCycleAsymmetricBandDebit_all_eq]
    exact sum_le_sum (fun i _ => payment i)

/-- The minimum asymmetric repair debit is at least 320 on the
padded four-cycle for every alternating sign choice and all origins,
even when exceptional cases can be marked individually. -/
theorem paddedCycle_minimumAsymmetricBandDebit_lower_of_alternating
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (alt : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2) :
    320 ≤ halfSixMinimumAsymmetricBandRepairDebit paddedCycleRows o s 0 := by
  obtain ⟨h,t,chosen,_,fits,value,_⟩ :=
    exists_minimum_halfSixAsymmetricBandRepairDebit paddedCycleRows o s 0
  obtain ⟨head,tail,allFits,affordable⟩ :=
    paddedCycle_exists_full_asymmetricBand_le_sourceDebit o s h t alt
  obtain ⟨_,_,_,best⟩ := exists_optimal_halfSixAsymmetricBand_at_widths paddedCycleRows o s h t 0
  have priced := best chosen (fun z _ on => fits z on)
  rw [value] at priced
  have le := (paddedCycle_allAsymmetricBandDebit_lower o s head tail alt allFits).trans affordable
  omega

set_option maxRecDepth 8192 in
/-- Over all origins and alternating signs, the exact optimum of
the asymmetric debit on this four-cycle is 320. -/
theorem paddedCycle_minimumAsymmetricBandDebit_alternating_attained :
    ∃ (o : Fin 4 → Fin 10) (s : Fin 4 → Bool),
      (∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2) ∧
      halfSixMinimumAsymmetricBandRepairDebit paddedCycleRows o s 0 = 320 := by
  obtain ⟨o,s,h,t,alt,fits,value⟩ := paddedCycle_allAsymmetricBandDebit_attained
  obtain ⟨_,_,_,_,_,_,best⟩ := exists_minimum_halfSixAsymmetricBandRepairDebit paddedCycleRows o s 0
  have upper := best h t (fun _ => True) (fun z on _ => fits z on)
  rw [value] at upper
  exact ⟨o,s,alt,le_antisymm upper (paddedCycle_minimumAsymmetricBandDebit_lower_of_alternating o s alt)⟩

end OnlineReachabilityPreservers.PaddedReflectionCycle
