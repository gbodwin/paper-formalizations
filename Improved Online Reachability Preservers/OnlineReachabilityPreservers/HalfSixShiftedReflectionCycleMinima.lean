import OnlineReachabilityPreservers.HalfSixShiftedReflectionCycleCases
import OnlineReachabilityPreservers.HalfSixShiftedReflectionReversedBlocks

namespace OnlineReachabilityPreservers
namespace PaddedReflectionCycle

open Finset
open scoped BigOperators Classical

private def cycleEdgeCharge (residue : ℕ) : ℕ :=
  let d := min residue (10 - residue)
  d * (110 - 11 * d)

private def cycleRowDebit (length first second T : ℕ) : ℕ :=
  let q := cycleEdgeCharge first
  let r := cycleEdgeCharge second
  let f := if (first + T) % 10 ≤ 2 * T then q else 0
  let g := if (second + T) % 10 ≤ 2 * T then r else 0
  q + r - (f + g) + min (f + g) (min 10 (2 * T) * length)

private def fourthCycleResidue (a b c : ℕ) : ℕ := (b + c + 15 - a) % 10

private def cycleUniformDebit (a b c T : ℕ) : ℕ :=
  let d := fourthCycleResidue a b c
  cycleRowDebit 32 a b T + cycleRowDebit 32 a c T +
    cycleRowDebit 32 c d T + cycleRowDebit 37 b d T

private def cycleUniformLower (T : ℕ) : ℕ := if T = 2 then 483 else 550

set_option maxRecDepth 65536 in
private theorem cycleUniformDebit_lower :
    ∀ (T : Fin 6) (a b c : Fin 10), cycleUniformLower T.val ≤ cycleUniformDebit a.val b.val c.val T.val := by
  decide +kernel

private theorem cycleUniformDebit_attained :
    ∀ (T : Fin 6), ∃ a b c : Fin 10, cycleUniformDebit a.val b.val c.val T.val = cycleUniformLower T.val := by
  decide +kernel

private theorem cycleSelectedRowDebit :
    cycleRowDebit 32 8 1 2 + cycleRowDebit 32 8 1 2 +
      cycleRowDebit 32 1 9 1 + cycleRowDebit 37 1 9 1 = 394 := by
  decide +kernel

private def normalizedBlockDebit (u v : Fin 10) (first second : Bool) : ℕ :=
  ∑ a ∈ range 16, ∑ b ∈ range 16, if a < b then
    let x := signedComparisonPositiveRanks u first a b
    let y := signedComparisonPositiveRanks v second (15 - b) (15 - a)
    commonPhaseCrossingOnlyCount 10 x.1 x.2 y.1 y.2
  else 0

set_option maxRecDepth 65536 in
private theorem reverseBlockSumAtEqualSign_lower :
    ∀ (u v : Fin 10) (direction : Bool), 172 ≤ normalizedBlockDebit u v direction direction := by
  intro u
  fin_cases u <;> decide +kernel

private def sameSignFloor (a b : Bool) : ℕ := if a = b then 172 else 0

private theorem sameSignFloor_cycle
    (a b c d : Bool)
    (nonalternating : a = b ∨ a = d ∨ b = c ∨ c = d) :
    664 ≤ min 320 (sameSignFloor a b + sameSignFloor a d) +
      min 320 (sameSignFloor a b + sameSignFloor b c) +
      min 320 (sameSignFloor b c + sameSignFloor c d) +
      min 370 (sameSignFloor a d + sameSignFloor c d) := by
  revert a b c d
  decide +kernel

private theorem paddedCycleOrigin_residues (o : Fin 4 → Fin 10) :
    (53 + (o 2).val + (o 3).val) % 10 =
      fourthCycleResidue
        ((16 + (o 0).val + (o 1).val) % 10)
        ((32 + (o 0).val + (o 3).val) % 10)
        ((32 + (o 1).val + (o 2).val) % 10) := by
  unfold fourthCycleResidue
  omega

private theorem paddedCycle_residue_attainable (a b c : Fin 10) :
    ∃ o : Fin 4 → Fin 10,
      (16 + (o 0).val + (o 1).val) % 10 = a.val ∧
      (32 + (o 0).val + (o 3).val) % 10 = b.val ∧
      (32 + (o 1).val + (o 2).val) % 10 = c.val := by
  let o₁ : Fin 10 := ⟨(a.val + 4) % 10, by omega⟩
  let o₃ : Fin 10 := ⟨(b.val + 8) % 10, by omega⟩
  let o₂ : Fin 10 := ⟨(c.val + 18 - o₁.val) % 10, by omega⟩
  refine ⟨![0, o₁, o₂, o₃], ?_, ?_, ?_⟩
  · change (16 + (a.val + 4) % 10) % 10 = a.val
    omega
  · change (32 + (b.val + 8) % 10) % 10 = b.val
    omega
  · change (32 + (a.val + 4) % 10 + (c.val + 18 - (a.val + 4) % 10) % 10) % 10 = c.val
    omega

private def cycleRowMinimum (length first second : ℕ) : ℕ :=
  (List.range 6).foldl (fun best t => min best (cycleRowDebit length first second t)) (10 * length)

private def cycleRowwiseDebit (a b c : ℕ) : ℕ :=
  let d := fourthCycleResidue a b c
  cycleRowMinimum 32 a b + cycleRowMinimum 32 a c +
    cycleRowMinimum 32 c d + cycleRowMinimum 37 b d

set_option maxRecDepth 65536 in
private theorem cycleRowwiseDebit_lower :
    ∀ (a b c : Fin 10), 394 ≤ cycleRowwiseDebit a.val b.val c.val := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem normalizedBlockDebit_opposite :
    ∀ (u v : Fin 10) (first second : Bool), first ≠ second →
      normalizedBlockDebit u v first second = cycleEdgeCharge ((16 + u.val + v.val) % 10) := by
  intro u
  fin_cases u <;> decide +kernel

private def blockOrigin (base : ℕ) (origin : Fin 10) : Fin 10 :=
  ⟨(base + origin.val) % 10, Nat.mod_lt _ (by decide)⟩

private theorem cycleBlockDebit_eq_normalized (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (e : Fin 4) :
    cycleBlockDebit o s e =
      normalizedBlockDebit (blockOrigin (cycleBases e).1 (o (cycleEdges e).1))
        (blockOrigin (cycleBases e).2 (o (cycleEdges e).2))
        (s (cycleEdges e).1) (s (cycleEdges e).2) := by
  let i := (cycleEdges e).1
  let j := (cycleEdges e).2
  let u := blockOrigin (cycleBases e).1 (o i)
  let v := blockOrigin (cycleBases e).2 (o j)
  let entry (a b : ℕ) :=
    if a < b then
      let p := signedComparisonPositiveRanks u (s i) a b
      let q := signedComparisonPositiveRanks v (s j) (15 - b) (15 - a)
      commonPhaseCrossingOnlyCount 10 p.1 p.2 q.1 q.2
    else 0
  have normalized :
      cycleBlockDebit o s e = ∑ a : Fin 16, ∑ b : Fin 16, entry a.val b.val := by
    unfold cycleBlockDebit
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases earlier : a < b
    · have value : a.val < b.val := earlier
      simp only [ite_eq_left earlier, ite_eq_left value, cycleRankCharge, entry]
      exact commonPhaseCrossingOnlyCount_signed_eq_of_block_bases
        (by decide) (o i) (o j) (s i) (s j) (cycleBases e).1 (cycleBases e).2
          a.val b.val (15 - b.val) (15 - a.val)
    · have value : ¬ a.val < b.val := earlier
      rw [ite_eq_right earlier]
      exact (ite_eq_right value).symm
  rw [normalized]
  change (∑ a : Fin 16, ∑ b : Fin 16, entry a.val b.val) = ∑ a ∈ range 16, ∑ b ∈ range 16, entry a b
  rw [sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro a ha
  rw [dite_eq_left (mem_range.mp ha), sum_fin_eq_sum_range]
  apply sum_congr rfl
  intro b hb
  rw [dite_eq_left (mem_range.mp hb)]

private theorem cycleBlockDebit_eq_cycleEdgeCharge (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (e : Fin 4) (opposite : s (cycleEdges e).1 ≠ s (cycleEdges e).2) :
    cycleBlockDebit o s e = cycleEdgeCharge (cycleResidue o e) := by
  rw [cycleBlockDebit_eq_normalized, normalizedBlockDebit_opposite _ _ _ _ opposite]
  congr 1
  unfold blockOrigin cycleResidue
  dsimp only
  omega

private theorem cycleBlockDebit_lower_of_sameSign (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (e : Fin 4) (same : s (cycleEdges e).1 = s (cycleEdges e).2) :
    172 ≤ cycleBlockDebit o s e := by
  rw [cycleBlockDebit_eq_normalized, ← same]
  apply reverseBlockSumAtEqualSign_lower

private def sourceEdges (i : Fin 4) : Fin 4 × Fin 4 :=
  ![(0,1), (0,2), (2,3), (1,3)] i

private theorem cycleSelectedEdgeDebit_eq_two
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (i : Fin 4) (Q : Fin 4 → Prop) :
    let a := (sourceEdges i).1
    let b := (sourceEdges i).2
    cycleSelectedEdgeDebit o s i Q =
      (if Q a then cycleBlockDebit o s a else 0) + (if Q b then cycleBlockDebit o s b else 0) := by
  fin_cases i <;> simp [cycleSelectedEdgeDebit, sourceEdges, cycleEdges, Fin.sum_univ_four] <;>
    split <;> split <;> simp_all

private theorem cycleEdgeFits_iff_of_opposite (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
    (e : Fin 4) (T : ℕ) (signs : s (cycleEdges e).1 ≠ s (cycleEdges e).2) :
    cycleEdgeFits o s T e ↔ (cycleResidue o e + T) % 10 ≤ 2 * T := by
  unfold cycleEdgeFits
  constructor
  · rintro (⟨_, hit⟩ | wide)
    · exact hit
    · omega
  · exact fun hit => Or.inl ⟨signs, hit⟩

private theorem cycleSourceDebit_eq_cycleRowDebit
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (i : Fin 4) (T : ℕ)
    (opposite : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2) :
    halfSixSourceDebitAtTolerance paddedCycleRows o s i T =
      cycleRowDebit (paddedCycleRows i).length
        (cycleResidue o (sourceEdges i).1) (cycleResidue o (sourceEdges i).2) T := by
  simp only [paddedCycleSourceDebit_eq, cycleSelectedEdgeDebit_eq_two,
    cycleBlockDebit_eq_cycleEdgeCharge o s _ (opposite _),
    cycleEdgeFits_iff_of_opposite o s _ _ (opposite _)]
  unfold cycleRowDebit
  dsimp only
  split <;> split <;> simp_all <;> omega

private theorem cycleSourceDebit_clamp
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (i : Fin 4) (T : ℕ) :
    halfSixSourceDebitAtTolerance paddedCycleRows o s i T =
      halfSixSourceDebitAtTolerance paddedCycleRows o s i (min T 5) := by
  by_cases narrow : T ≤ 5
  · rw [min_eq_left narrow]
  have wide : 10 ≤ 2*T := by omega
  rw [min_eq_right (by omega : 5 ≤ T), paddedCycleSourceDebit_eq, paddedCycleSourceDebit_eq]
  have allFit (e : Fin 4) : cycleEdgeFits o s T e := Or.inr wide
  have allClamp (e : Fin 4) : cycleEdgeFits o s 5 e := Or.inr (by decide)
  simp only [cycleSelectedEdgeDebit_eq_two, allFit, allClamp, min_eq_left wide,
    show min 10 (2 * 5) = 10 by decide, ite_true, not_true, ite_false, Nat.add_zero]


private def cycleEdgeSameSignFloor (s : Fin 4 → Bool) (e : Fin 4) : ℕ :=
  sameSignFloor (s (cycleEdges e).1) (s (cycleEdges e).2)

private theorem cycleBlockDebit_ge_floor (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (e : Fin 4) :
    cycleEdgeSameSignFloor s e ≤ cycleBlockDebit o s e := by
  unfold cycleEdgeSameSignFloor sameSignFloor
  split
  · exact cycleBlockDebit_lower_of_sameSign o s e ‹_›
  · exact Nat.zero_le _

private theorem cycleSourceDebit_ge_sameSignFloor
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (i : Fin 4) (T : ℕ) :
    min (10 * (paddedCycleRows i).length)
      (cycleEdgeSameSignFloor s (sourceEdges i).1 + cycleEdgeSameSignFloor s (sourceEdges i).2) ≤
      halfSixSourceDebitAtTolerance paddedCycleRows o s i T := by
  rw [paddedCycleSourceDebit_eq]
  simp only [cycleSelectedEdgeDebit_eq_two]
  by_cases wide : 10 ≤ 2*T
  · have fits (e : Fin 4) : cycleEdgeFits o s T e := Or.inr wide
    simp only [fits, min_eq_left wide, ite_true, not_true, ite_false, Nat.add_zero]
    exact min_le_min_left _ (Nat.add_le_add (cycleBlockDebit_ge_floor o s _) (cycleBlockDebit_ge_floor o s _))
  · have contribution (e : Fin 4) :
        cycleEdgeSameSignFloor s e ≤ (if ¬cycleEdgeFits o s T e then cycleBlockDebit o s e else 0) := by
      by_cases same : s (cycleEdges e).1 = s (cycleEdges e).2
      · have nf : ¬cycleEdgeFits o s T e := by simp [cycleEdgeFits, same, wide]
        rw [ite_eq_left nf]
        exact cycleBlockDebit_ge_floor o s e
      · simp [cycleEdgeSameSignFloor, sameSignFloor, same]
    refine (min_le_right _ _).trans ((Nat.add_le_add (contribution _) (contribution _)).trans ?_)
    by_cases first : cycleEdgeFits o s T (sourceEdges i).1 <;>
      by_cases second : cycleEdgeFits o s T (sourceEdges i).2 <;>
      simp [first, second]

private theorem cycleTotalDebit_ge_nonalternating
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (T : Fin 4 → ℕ)
    (nonalternating : ¬ ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2) :
    664 ≤ ∑ i, halfSixSourceDebitAtTolerance paddedCycleRows o s i (T i) := by
  have same : s 0 = s 1 ∨ s 0 = s 3 ∨ s 1 = s 2 ∨ s 2 = s 3 := by
    push Not at nonalternating
    obtain ⟨e, he⟩ := nonalternating
    fin_cases e
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr he))
  calc
    664 ≤ ∑ i : Fin 4, min (10 * (paddedCycleRows i).length)
      (cycleEdgeSameSignFloor s (sourceEdges i).1 + cycleEdgeSameSignFloor s (sourceEdges i).2) := by
      rw [Fin.sum_univ_four]
      exact sameSignFloor_cycle (s 0) (s 1) (s 2) (s 3) same
    _ ≤ _ := sum_le_sum (fun i _ => cycleSourceDebit_ge_sameSignFloor o s i (T i))

private theorem cycleResidue_of_origin (o : Fin 4 → Fin 10) :
    cycleResidue o 3 = fourthCycleResidue (cycleResidue o 0) (cycleResidue o 1) (cycleResidue o 2) :=
  paddedCycleOrigin_residues o

private theorem cycleSourceDebit_sum_of_opposite
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (T : ℕ)
    (opposite : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2) :
    (∑ i, halfSixSourceDebitAtTolerance paddedCycleRows o s i T) =
      cycleUniformDebit (cycleResidue o 0) (cycleResidue o 1) (cycleResidue o 2) T := by
  simp only [cycleSourceDebit_eq_cycleRowDebit o s _ _ opposite, Fin.sum_univ_four]
  change cycleRowDebit 32 (cycleResidue o 0) (cycleResidue o 1) T +
    cycleRowDebit 32 (cycleResidue o 0) (cycleResidue o 2) T +
    cycleRowDebit 32 (cycleResidue o 2) (cycleResidue o 3) T +
    cycleRowDebit 37 (cycleResidue o 1) (cycleResidue o 3) T = _
  rw [cycleResidue_of_origin]
  rfl

private theorem cycleResidue_lt (o : Fin 4 → Fin 10) (e : Fin 4) : cycleResidue o e < 10 :=
  Nat.mod_lt _ (by decide)

private theorem paddedCycleUniformSourceDebit_lower
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (T : ℕ) :
    483 ≤ ∑ i, halfSixSourceDebitAtTolerance paddedCycleRows o s i T := by
  by_cases opposite : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2
  · simp_rw [cycleSourceDebit_clamp o s _ T]
    rw [cycleSourceDebit_sum_of_opposite o s _ opposite]
    have exactBound := cycleUniformDebit_lower
      ⟨min T 5, Nat.lt_of_le_of_lt (min_le_right _ _) (by decide)⟩
      ⟨cycleResidue o 0, cycleResidue_lt o 0⟩
      ⟨cycleResidue o 1, cycleResidue_lt o 1⟩
      ⟨cycleResidue o 2, cycleResidue_lt o 2⟩
    have floor : 483 ≤ cycleUniformLower (min T 5) := by
      unfold cycleUniformLower
      split <;> decide
    exact floor.trans exactBound
  · exact (by decide : 483 ≤ 664).trans (cycleTotalDebit_ge_nonalternating o s (fun _ => T) opposite)

def witnessOrigins : Fin 4 → Fin 10 := ![0,2,7,9]
def witnessSigns : Fin 4 → Bool := ![true,false,true,false]
def witnessTolerance : Fin 4 → ℕ := ![2,2,1,1]

/-- The tolerances 2, 2, 1, 1 attain total source debit 394. -/
theorem paddedCycleWitDebit :
    ∑ i, halfSixSourceDebitAtTolerance paddedCycleRows witnessOrigins witnessSigns i (witnessTolerance i) =
      394 := by
  have opposite : ∀ e, witnessSigns (cycleEdges e).1 ≠ witnessSigns (cycleEdges e).2 := by
    decide +kernel
  simp only [cycleSourceDebit_eq_cycleRowDebit witnessOrigins witnessSigns _ _ opposite, Fin.sum_univ_four]
  exact cycleSelectedRowDebit

theorem paddedCycleWitRowwiseUpper :
    halfSixMinimumRowwiseBandRepairDebit paddedCycleRows witnessOrigins witnessSigns 0 ≤ 394 := by
  obtain ⟨chosen, valid, exactCost, _⟩ :=
    exists_optimal_halfSixRowwiseBand_at_tolerances
      paddedCycleRows witnessOrigins witnessSigns witnessTolerance 0
  obtain ⟨_,_,_,_,_,best⟩ := exists_minimum_halfSixRowwiseBandRepairDebit
    paddedCycleRows witnessOrigins witnessSigns 0
  apply (best witnessTolerance chosen (fun z _ hit => valid z hit)).trans
  rw [exactCost, paddedCycleRows_longCornerDebit, paddedCycleWitDebit]
  simp

set_option maxRecDepth 65536 in
/-- With width ten and retention factor ten, the rowwise choice
gives capped half-six-free output within both witness budgets. -/
theorem paddedCycleWitCapped :
    ∃ v ≤ 69, ∃ q ≤ 40, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (SourceAudit.BeforeIn clean) 6 ∧
      133 ≤ 10 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ 133 ∧
      listOutputAverageCaps clean := by
  have e := paddedCycleWitRowwiseUpper
  have result := regularization_list_output_average_half_six_of_minimum_rowwise_band_debit
    (p := 40) (D := 2) (retention := 10) paddedCycleRows paddedCycleRows_nodup
    (paddedCycleRows_halfFree 6) (by decide) witnessOrigins witnessSigns 0
    (by decide +kernel) (by rw [paddedCycleRows_mass]; decide) paddedCycleRows_degree (by
      dsimp only
      rw [paddedCycleRows_mass]
      have reduced : (halfSixMinimumRowwiseBandRepairDebit paddedCycleRows witnessOrigins witnessSigns 0 : ℚ)
        ≤ 394 := by exact_mod_cast e
      change (133 : ℚ) + 10 *
        ((halfSixMinimumRowwiseBandRepairDebit paddedCycleRows witnessOrigins witnessSigns 0 : ℚ) / 10 + 80)
        ≤ 1330
      linarith)
  simpa only [paddedCycleRows_mass] using result


theorem paddedCycleUniform_attains :
    ∃ (o : Fin 4 → Fin 10) (s : Fin 4 → Bool),
      (∑ i, halfSixSourceDebitAtTolerance paddedCycleRows o s i 2) = 483 := by
  obtain ⟨a,b,c,eq⟩ := cycleUniformDebit_attained (2 : Fin 6)
  obtain ⟨o,ha,hb,hc⟩ := paddedCycle_residue_attainable a b c
  have opposite : ∀ e, witnessSigns (cycleEdges e).1 ≠ witnessSigns (cycleEdges e).2 := by
    decide +kernel
  refine ⟨o, witnessSigns, ?_⟩
  rw [cycleSourceDebit_sum_of_opposite o witnessSigns 2 opposite]
  change cycleUniformDebit
    ((16 + (o 0).val + (o 1).val) % 10)
    ((32 + (o 0).val + (o 3).val) % 10)
    ((32 + (o 1).val + (o 2).val) % 10) 2 = 483
  rw [ha,hb,hc]
  exact eq

private theorem foldl_min_le_init (f : ℕ → ℕ) (xs : List ℕ) (init : ℕ) :
    xs.foldl (fun best t => min best (f t)) init ≤ init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
    change xs.foldl (fun best t => min best (f t)) (min init (f x)) ≤ init
    exact (ih _).trans (min_le_left _ _)

private theorem foldl_min_le_member (f : ℕ → ℕ) (xs : List ℕ) (init t : ℕ)
    (member : t ∈ xs) :
    xs.foldl (fun best t => min best (f t)) init ≤ f t := by
  induction xs generalizing init with
  | nil => cases member
  | cons x xs ih =>
    change xs.foldl (fun best t => min best (f t)) (min init (f x)) ≤ f t
    rcases List.mem_cons.mp member with rfl | rest
    · exact (foldl_min_le_init f xs (min init (f t))).trans (min_le_right _ _)
    · exact ih _ rest

private theorem cycleSourceDebit_ge_rowMinimum
    (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (i : Fin 4) (T : ℕ)
    (opposite : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2) :
    cycleRowMinimum (paddedCycleRows i).length
        (cycleResidue o (sourceEdges i).1) (cycleResidue o (sourceEdges i).2) ≤
      halfSixSourceDebitAtTolerance paddedCycleRows o s i T := by
  rw [cycleSourceDebit_clamp, cycleSourceDebit_eq_cycleRowDebit o s _ _ opposite]
  exact foldl_min_le_member _ (List.range 6) _ _ (List.mem_range.mpr (by omega))

theorem paddedCycleRowwiseSourceDebit_lower (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (T : Fin 4 → ℕ) :
    394 ≤ ∑ i, halfSixSourceDebitAtTolerance paddedCycleRows o s i (T i) := by
  by_cases opposite : ∀ e, s (cycleEdges e).1 ≠ s (cycleEdges e).2
  · calc
      394 ≤ ∑ i : Fin 4, cycleRowMinimum (paddedCycleRows i).length
        (cycleResidue o (sourceEdges i).1) (cycleResidue o (sourceEdges i).2) := by
        rw [Fin.sum_univ_four]
        change 394 ≤ cycleRowMinimum 32 (cycleResidue o 0) (cycleResidue o 1) +
          cycleRowMinimum 32 (cycleResidue o 0) (cycleResidue o 2) +
          cycleRowMinimum 32 (cycleResidue o 2) (cycleResidue o 3) +
          cycleRowMinimum 37 (cycleResidue o 1) (cycleResidue o 3)
        rw [cycleResidue_of_origin]
        exact cycleRowwiseDebit_lower
          ⟨cycleResidue o 0, cycleResidue_lt o 0⟩
          ⟨cycleResidue o 1, cycleResidue_lt o 1⟩
          ⟨cycleResidue o 2, cycleResidue_lt o 2⟩
      _ ≤ _ := sum_le_sum (fun i _ => cycleSourceDebit_ge_rowMinimum o s i (T i) opposite)
  · exact (by decide : 394 ≤ 664).trans (cycleTotalDebit_ge_nonalternating o s T opposite)


/-- Every choice of origins and signs has optimized rowwise debit
at least 394. The explicit witness attains it. -/
theorem paddedCycleRowwiseMinimum_exact :
    (∀ (o : Fin 4 → Fin 10) (s : Fin 4 → Bool),
      394 ≤ halfSixMinimumRowwiseBandRepairDebit paddedCycleRows o s 0) ∧
    halfSixMinimumRowwiseBandRepairDebit paddedCycleRows witnessOrigins witnessSigns 0 = 394 := by
  have lower (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) :
      394 ≤ halfSixMinimumRowwiseBandRepairDebit paddedCycleRows o s 0 := by
    obtain ⟨T, chosen, _, valid, actual, _⟩ :=
      exists_minimum_halfSixRowwiseBandRepairDebit paddedCycleRows o s 0
    obtain ⟨_,_,_,atT⟩ :=
      exists_optimal_halfSixRowwiseBand_at_tolerances paddedCycleRows o s T 0
    have comparison := atT chosen (fun z _ selected => valid z selected)
    dsimp only at comparison
    rw [actual] at comparison
    have bound := paddedCycleRowwiseSourceDebit_lower o s T
    omega
  exact ⟨lower, le_antisymm paddedCycleWitRowwiseUpper (lower _ _)⟩

private theorem paddedCycleDebit_sum_le {o : Fin 4 → Fin 10} {s : Fin 4 → Bool}
    (T : Fin 4 → ℕ) (chosen : Fin 4 × Fin 4 × Fin 69 × Fin 69 → Prop)
    (valid : ∀ z ∈ halfSixSignedOppositeCases paddedCycleRows, chosen z →
      halfSixOppositeCaseFitsRowwiseBand paddedCycleRows o s T z) :
    (∑ i, halfSixSourceDebitAtTolerance paddedCycleRows o s i (T i)) ≤
      halfSixRowwiseBandRepairDebit paddedCycleRows o s T 0 chosen := by
  obtain ⟨_,_,_,best⟩ := exists_optimal_halfSixRowwiseBand_at_tolerances paddedCycleRows o s T 0
  exact (Nat.le_add_left _ _).trans (best chosen valid)

/-- Even with arbitrary origins, signs and choices of admissible
comparisons, one shared tolerance needs a charge of at least 483.
The bound is attained at a shared tolerance of two. -/
theorem paddedCycleUniformMinimum_exact :
    (∀ (o : Fin 4 → Fin 10) (s : Fin 4 → Bool) (T : ℕ)
      (chosen : Fin 4 × Fin 4 × Fin 69 × Fin 69 → Prop),
      (∀ z ∈ halfSixSignedOppositeCases paddedCycleRows, chosen z →
        halfSixOppositeCaseFitsRowwiseBand paddedCycleRows o s (fun _ => T) z) →
      483 ≤ halfSixRowwiseBandRepairDebit paddedCycleRows o s (fun _ => T) 0 chosen) ∧
    ∃ (o : Fin 4 → Fin 10) (s : Fin 4 → Bool)
      (chosen : Fin 4 × Fin 4 × Fin 69 × Fin 69 → Prop),
      (∀ z, chosen z → halfSixOppositeCaseFitsRowwiseBand paddedCycleRows o s (fun _ => 2) z) ∧
      halfSixRowwiseBandRepairDebit paddedCycleRows o s (fun _ => 2) 0 chosen = 483 := by
  constructor
  · intro o s T chosen valid
    exact (paddedCycleUniformSourceDebit_lower o s T).trans (paddedCycleDebit_sum_le _ chosen valid)
  · obtain ⟨o,s,value⟩ := paddedCycleUniform_attains
    obtain ⟨chosen,valid,exactCost,_⟩ :=
      exists_optimal_halfSixRowwiseBand_at_tolerances paddedCycleRows o s (fun _ => 2) 0
    refine ⟨o,s,chosen,valid,?_⟩
    rw [exactCost, paddedCycleRows_longCornerDebit, value]
    simp

end PaddedReflectionCycle
end OnlineReachabilityPreservers
