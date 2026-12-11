import OnlineReachabilityPreservers.HalfSixShiftedReflectionAsymmetricSameSign
import OnlineReachabilityPreservers.HalfSixShiftedReflectionCycleAsymmetricOptimal

namespace OnlineReachabilityPreservers.PaddedReflectionCycle

open Finset
open scoped BigOperators Classical

private def cycleNormalizedOrigin (o : Fin 4 → Fin 10) (e : Fin 4) (d : Bool) : Fin 10 :=
  ⟨((if d then (cycleBases e).2 else (cycleBases e).1) + (o (cycleDirections e d).1).val) % 10,
    Nat.mod_lt _ (by decide)⟩

private theorem cycleSameSignRankCharge (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (e : Fin 4) (d : Bool) (a b : Fin 16) (same : s (cycleEdges e).1 = s (cycleEdges e).2) :
    cycleRankCharge o s e a b = lengthSixteenSameSignCaseCharge (cycleNormalizedOrigin o e d)
      (cycleNormalizedOrigin o e (!d)) (s (cycleDirections e d).1) d a b := by
  let i := (cycleEdges e).1
  let j := (cycleEdges e).2
  let baseI := (cycleBases e).1
  let baseJ := (cycleBases e).2
  let o' := cycleNormalizedOrigin o e false
  let p' := cycleNormalizedOrigin o e true
  let f := signedComparisonPositiveRanks o' (s i) a.val b.val
  let g := signedComparisonPositiveRanks p' (s j) (15-b.val) (15-a.val)
  have norm : cycleRankCharge o s e a b = commonPhaseCrossingOnlyCount 10 f.1 f.2 g.1 g.2 :=
    commonPhaseCrossingOnlyCount_signed_eq_of_block_bases (by decide) (o i) (o j) (s i) (s j)
      baseI baseJ a.val b.val (15-b.val) (15-a.val)
  have eqSigns : s i = s j := same
  cases d
  · rw [norm]
    change commonPhaseCrossingOnlyCount 10 f.1 f.2 g.1 g.2 =
      lengthSixteenSameSignCaseCharge o' p' (s i) false a b
    change _ = commonPhaseCrossingOnlyCount 10 f.1 f.2
      (signedComparisonPositiveRanks p' (s i) (15-b.val) (15-a.val)).1
      (signedComparisonPositiveRanks p' (s i) (15-b.val) (15-a.val)).2
    dsimp only [g]
    rw [eqSigns]
  · rw [norm]
    change commonPhaseCrossingOnlyCount 10 f.1 f.2 g.1 g.2 =
      lengthSixteenSameSignCaseCharge p' o' (s j) true a b
    rw [commonPhaseCrossingOnlyCount_comm_of_equal_clipped_spans (by decide)]
    · change _ = commonPhaseCrossingOnlyCount 10 g.1 g.2
        (signedComparisonPositiveRanks o' (s j) a.val b.val).1
        (signedComparisonPositiveRanks o' (s j) a.val b.val).2
      dsimp only [f]
      rw [eqSigns]
    · simp only [f, g, signedComparisonPositiveRanks_span]
      have ha := a.isLt
      have hb := b.isLt
      congr 1
      omega

private theorem cycleSameSignRankFit (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (h t : Fin 4 → ℕ) (e : Fin 4) (d : Bool) (a b : Fin 16)
    (same : s (cycleEdges e).1 = s (cycleEdges e).2)
    (short : h (cycleDirections e d).1 + t (cycleDirections e d).1 < 10) :
    halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s h t (paddedCycleCase (e,d,a,b)) ↔
      asymmetricThresholdFits 10 (h (cycleDirections e d).1) (t (cycleDirections e d).1)
        (lengthSixteenSameSignCaseWidth (cycleNormalizedOrigin o e d)
          (cycleNormalizedOrigin o e (!d)) (s (cycleDirections e d).1) d a b) := by
  obtain ⟨_,_,ia,ja⟩ := cycleLabel_indices e a
  obtain ⟨_,_,ib,jb⟩ := cycleLabel_indices e b
  have ha := a.isLt
  have hb := b.isLt
  cases d
  · change halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s h t
      ((cycleEdges e).1,(cycleEdges e).2,cycleLabel e a,cycleLabel e b) ↔ _
    rw [halfSixOppositeCaseFitsAsymmetricBand_iff_sameSign paddedCycleRows o s h t
      (cycleEdges e).1 (cycleEdges e).2 (cycleLabel e a) (cycleLabel e b) short same
      (by rw [ia,ib,ja,jb]; omega), ia,ib,ja,jb]
    rw [signedComparisonTailWidth_eq_of_block_bases (by decide), ← same]
    rfl
  · change halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s h t
      ((cycleEdges e).2,(cycleEdges e).1,cycleLabel e b,cycleLabel e a) ↔ _
    rw [halfSixOppositeCaseFitsAsymmetricBand_iff_sameSign paddedCycleRows o s h t
      (cycleEdges e).2 (cycleEdges e).1 (cycleLabel e b) (cycleLabel e a) short same.symm
      (by rw [ia,ib,ja,jb]; omega), ia,ib,ja,jb]
    rw [signedComparisonTailWidth_eq_of_block_bases (by decide), same]
    rfl

/-- A narrow band leaves at least eighty units of individually charged
comparisons in each directed equal-sign block of the padded cycle. -/
theorem paddedCycle_sameSignExceptionalBlock_lower (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (e : Fin 4) (d : Bool) (head tail : ℕ)
    (same : s (cycleEdges e).1 = s (cycleEdges e).2) (short : head + tail ≤ 4) :
    80 ≤ ∑ a : Fin 16, ∑ b : Fin 16, if a < b ∧
        ¬ halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s (fun _ => head) (fun _ => tail)
          (paddedCycleCase (e,d,a,b)) then cycleRankCharge o s e a b else 0 := by
  apply (lengthSixteenSameSignExceptional_lower (cycleNormalizedOrigin o e d)
    (cycleNormalizedOrigin o e (!d)) (s (cycleDirections e d).1) d head tail short).trans_eq
  unfold lengthSixteenSameSignExceptional
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  have correspondence := cycleSameSignRankFit o s (fun _ => head) (fun _ => tail) e d a b same
    (by omega)
  have charge := cycleSameSignRankCharge o s e d a b same
  by_cases ordered : a < b
  · by_cases fits : halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s
        (fun _ => head) (fun _ => tail) (paddedCycleCase (e,d,a,b))
    · simp [ordered, fits, correspondence.mp fits]
    · simp [ordered, fits, mt correspondence.mpr fits, charge]
  · simp [ordered]

/-- Sum the exceptional charges of the equal-sign blocks incident to one row. -/
theorem paddedCycle_narrowSourceDebit_lower (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (i : Fin 4) (head tail : ℕ) (short : head + tail ≤ 4) :
    80 * (∑ e : Fin 4, ∑ d : Bool,
      if (cycleDirections e d).1 = i ∧ s (cycleEdges e).1 = s (cycleEdges e).2
        then (1 : ℕ) else 0) ≤
      halfSixSourceDebitAtAsymmetricWidths paddedCycleRows o s i (head,tail) := by
  let fit := halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s (fun _ => head) (fun _ => tail)
  let cases := halfSixSignedOppositeCases paddedCycleRows
  let cost (z : Fin 4 × Fin 4 × Fin 69 × Fin 69) :=
    halfSixSignedOppositePairDebitOn paddedCycleRows o s {z}
  change _ ≤ min (min 10 (head + tail) * (paddedCycleRows i).length)
    (∑ z ∈ cases.filter (fun z => z.1 = i ∧ fit z), cost z) +
    ∑ z ∈ cases.filter (fun z => z.1 = i ∧ ¬fit z), cost z
  refine le_trans ?_ (Nat.le_add_left _ _)
  have ledger := paddedCycleCase_charge_sum_of_rank_property o s i (fun z => ¬ fit z)
  calc
    _ ≤ _ := ?_
    _ = _ := ledger.symm
    _ = _ := by
      apply sum_congr _ (fun _ _ => rfl)
      ext z
      simp only [mem_filter, cases]
  simp only [mul_sum]
  apply sum_le_sum
  intro e _
  apply sum_le_sum
  intro d _
  by_cases present : (cycleDirections e d).1 = i ∧ s (cycleEdges e).1 = s (cycleEdges e).2
  · rw [ite_eq_left present, mul_one, ite_eq_left present.1]
    refine (paddedCycle_sameSignExceptionalBlock_lower o s e d head tail present.2 short).trans_eq ?_
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases paid : a < b ∧ ¬fit (paddedCycleCase (e,d,a,b))
    · simp only [ite_eq_left paid, fit] at *
    · simp only [ite_eq_right paid, fit] at *
  · simp only [ite_eq_right present, Nat.mul_zero, Nat.zero_le]


/-- Number of incident equal-sign blocks in one row of the padded cycle. -/
def cycleRowSameSignCount (s : Fin 4 → Bool) (i : Fin 4) : ℕ :=
  let ends := sourceEdges i
  (if s (cycleEdges ends.1).1 = s (cycleEdges ends.1).2 then 1 else 0) +
    (if s (cycleEdges ends.2).1 = s (cycleEdges ends.2).2 then 1 else 0)

theorem cycleRowSameSignCount_le_two (s : Fin 4 → Bool) (i : Fin 4) :
    cycleRowSameSignCount s i ≤ 2 := by
  dsimp only [cycleRowSameSignCount]
  split <;> split <;> decide

theorem cycleRowSameSignCount_eq_direction_sum (s : Fin 4 → Bool) (i : Fin 4) :
    cycleRowSameSignCount s i = ∑ e : Fin 4, ∑ d : Bool,
      if (cycleDirections e d).1 = i ∧
        s (cycleEdges e).1 = s (cycleEdges e).2 then (1 : ℕ) else 0 := by
  fin_cases i <;> simp [cycleRowSameSignCount, Fin.sum_univ_four,
    sourceEdges, cycleEdges, cycleDirections, add_comm] <;> rfl

/-- Each equal-sign edge appears from both endpoints, and a nonalternating
sign pattern has at least two such edges on the four-cycle. -/
theorem cycleRowSameSignCount_sum_lower (s : Fin 4 → Bool)
    (same : ∃ e, s (cycleEdges e).1 = s (cycleEdges e).2) :
    4 ≤ ∑ i : Fin 4, cycleRowSameSignCount s i := by
  have finite : ∀ a b c d : Bool,
      let signs : Fin 4 → Bool := ![a,b,c,d]
      (∃ e, signs (cycleEdges e).1 = signs (cycleEdges e).2) →
        4 ≤ ∑ i : Fin 4, cycleRowSameSignCount signs i := by decide +kernel
  have eqSigns : ![s 0, s 1, s 2, s 3] = s := by
    funext i
    fin_cases i <;> rfl
  rw [← eqSigns] at same ⊢
  exact finite _ _ _ _ same

private theorem min_add_lower_of_both {band fitted exceptional lower : ℕ}
    (withinBand : lower ≤ band) (withinTotal : lower ≤ fitted + exceptional) :
    lower ≤ min band fitted + exceptional := by
  by_cases cheapBand : band ≤ fitted
  · rw [min_eq_left cheapBand]
    omega
  · rw [min_eq_right (Nat.le_of_not_ge cheapBand)]
    exact withinTotal

set_option maxRecDepth 8192 in
private theorem paddedCycle_wideSourceDebit_lower (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (i : Fin 4) (head tail : ℕ) (wide : 5 ≤ head + tail)
    (sameSignLower : ∀ e : Fin 4, s (cycleEdges e).1 = s (cycleEdges e).2 →
      172 ≤ cycleBlockDebit o s e) :
    80 * cycleRowSameSignCount s i ≤
      halfSixSourceDebitAtAsymmetricWidths paddedCycleRows o s i (head,tail) := by
  classical
  let fit := halfSixOppositeCaseFitsAsymmetricBand paddedCycleRows o s (fun _ => head) (fun _ => tail)
  let cases := halfSixSignedOppositeCases paddedCycleRows
  let cost (z : Fin 4 × Fin 4 × Fin 69 × Fin 69) :=
    halfSixSignedOppositePairDebitOn paddedCycleRows o s {z}
  change _ ≤ min (min 10 (head + tail) * (paddedCycleRows i).length)
    (∑ z ∈ cases.filter (fun z => z.1 = i ∧ fit z), cost z) +
    ∑ z ∈ cases.filter (fun z => z.1 = i ∧ ¬fit z), cost z
  apply min_add_lower_of_both
  · have count := cycleRowSameSignCount_le_two s i
    have len : 32 ≤ (paddedCycleRows i).length := by
      have finite : ∀ j : Fin 4, 32 ≤ (paddedCycleRows j).length := by decide +kernel
      exact finite i
    calc
      _ ≤ 5 * 32 := by omega
      _ ≤ _ := Nat.mul_le_mul (le_min (by decide) wide) len
  · let same (e : Fin 4) := s (cycleEdges e).1 = s (cycleEdges e).2
    have exactSum := paddedCycleCase_charge_sum_of_edge_property o s i (fun z => s z.1 = s z.2.1)
      same (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => eq_comm)
    have partition := sum_filter_add_sum_filter_not (cases.filter (fun z => z.1 = i)) fit cost
    simp only [filter_filter] at partition
    rw [partition]
    calc
      _ ≤ cycleSelectedEdgeDebit o s i same := by
        rw [cycleSelectedEdgeDebit_eq_two]
        dsimp only [cycleRowSameSignCount]
        by_cases first : same (sourceEdges i).1 <;> by_cases second : same (sourceEdges i).2 <;>
          simp only [same] at first second <;> simp only [same, first, second, ite_true, ite_false]
        · have a := sameSignLower _ first
          have b := sameSignLower _ second
          omega
        · have a := sameSignLower _ first
          omega
        · have b := sameSignLower _ second
          omega
        · omega
      _ = ∑ z ∈ cases.filter (fun z => z.1 = i ∧ s z.1 = s z.2.1), cost z := by
        refine exactSum.symm.trans ?_
        apply sum_congr _ (fun _ _ => rfl)
        ext z
        simp only [mem_filter, cases]
      _ ≤ _ := by
        apply sum_le_sum_of_subset
        intro a ha
        rcases mem_filter.mp ha with ⟨valid, source, _⟩
        exact mem_filter.mpr ⟨valid, source⟩

set_option maxRecDepth 8192 in
/-- The width-ten padded cycle has asymmetric debit at least 320
for arbitrary row origins and signs, including individually paid comparisons. -/
theorem paddedCycle_minimumAsymmetricBandDebit_lower
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) :
    320 ≤ halfSixMinimumAsymmetricBandRepairDebit paddedCycleRows o s 0 := by
  classical
  by_cases alt : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2
  · exact paddedCycle_minimumAsymmetricBandDebit_lower_of_alternating o s alt
  · have nonalt : ∃ e, s (cycleEdges e).1 = s (cycleEdges e).2 := by
      simpa only [not_forall, not_not] using alt
    obtain ⟨h,t,chosen,_,fits,value,_⟩ :=
      exists_minimum_halfSixAsymmetricBandRepairDebit paddedCycleRows o s 0
    obtain ⟨_,_,_,best⟩ := exists_optimal_halfSixAsymmetricBand_at_widths paddedCycleRows o s h t 0
    have priced := best chosen (fun z _ on => fits z on)
    rw [value] at priced
    have localBound (i : Fin 4) : 80 * cycleRowSameSignCount s i ≤
        halfSixSourceDebitAtAsymmetricWidths paddedCycleRows o s i (h i,t i) := by
      by_cases short : h i + t i ≤ 4
      · rw [cycleRowSameSignCount_eq_direction_sum]
        exact paddedCycle_narrowSourceDebit_lower o s i _ _ short
      · exact paddedCycle_wideSourceDebit_lower o s i _ _ (by omega) (cycleBlockDebit_lower_of_sameSign o s)
    calc
      320 = 80 * 4 := rfl
      _ ≤ 80 * ∑ i : Fin 4, cycleRowSameSignCount s i :=
        Nat.mul_le_mul_left 80 (cycleRowSameSignCount_sum_lower s nonalt)
      _ = ∑ i, 80 * cycleRowSameSignCount s i := mul_sum ..
      _ ≤ ∑ i, halfSixSourceDebitAtAsymmetricWidths paddedCycleRows o s i (h i,t i) :=
        sum_le_sum (fun i _ => localBound i)
      _ ≤ _ := by omega


/-- The lower bound is attained in the padded cycle for some origins
and signs, at total debit 320. -/
theorem paddedCycle_minimumAsymmetricBandDebit_attained :
    ∃ (o : Fin 4 → Fin 10) (s : Fin 4 → Bool),
      halfSixMinimumAsymmetricBandRepairDebit paddedCycleRows o s 0 = 320 := by
  obtain ⟨o,s,_,price⟩ := paddedCycle_minimumAsymmetricBandDebit_alternating_attained
  exact ⟨o,s,price⟩

end OnlineReachabilityPreservers.PaddedReflectionCycle
