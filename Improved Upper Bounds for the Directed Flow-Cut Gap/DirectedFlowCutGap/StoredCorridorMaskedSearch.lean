import DirectedFlowCutGap.StoredCorridorMaskedLower

namespace DirectedFlowCutGap.StoredCorridorMaskedSearch

open scoped NNRat BigOperators
open BinaryRational (Fraction decode StoredBounded)
open BinaryFractionalRows (Row get)
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge PriceBoundSearchWork priceBoundCutWork)
open StoredCorridorCutMask (Mask toCut)
open StoredCorridorScore (price lowerWidth)
open EncodedRoundingInput (arrayBound)

variable {n : ℕ}

inductive Candidates (n : ℕ)
  | empty
  | cons (edge : Edge n) (remaining : Mask n) (tail : Candidates n)

def Candidates.edges : Candidates n → List (Edge n)
  | .empty => []
  | .cons edge _ tail => edge :: tail.edges

def Candidates.remaining : Candidates n → Mask n
  | .empty => StoredCorridorCutMask.empty n
  | .cons _ remaining _ => remaining

def Candidates.valid : Candidates n → Prop
  | .empty => True
  | .cons edge remaining tail => toCut remaining = (edge :: tail.edges).toFinset ∧ tail.valid

def prepare : List (Edge n) → Candidates n × ℕ
  | [] => (.empty, 1)
  | edge :: rest =>
    let tail := prepare rest
    let remaining := StoredCorridorCutMask.addEdge tail.1.remaining edge
    (.cons edge remaining.1 tail.1, tail.2 + remaining.2 + 1)

private theorem valid_remaining (candidates : Candidates n) (valid : candidates.valid) :
    toCut candidates.remaining = candidates.edges.toFinset := by
  cases candidates with
  | empty => exact StoredCorridorCutMask.empty_cut _
  | cons _ _ _ => exact valid.1

theorem prepare_correct (edges : List (Edge n)) :
    (prepare edges).1.edges = edges ∧ (prepare edges).1.valid := by
  induction edges with
  | nil => exact ⟨rfl, trivial⟩
  | cons e rest ih =>
    refine ⟨congrArg (List.cons e) ih.1, ?_, ih.2⟩
    rw [StoredCorridorCutMask.addEdge_cut, valid_remaining _ ih.2, List.toFinset_cons]

theorem prepare_paid (edges : List (Edge n)) :
    (prepare edges).2 ≤ edges.length * (StoredCorridorCutMask.addEdgeBudget n+1) + 1 := by
  induction edges with
  | nil => simp [prepare]
  | cons e rest ih =>
    have updated := StoredCorridorCutMask.addEdge_paid (prepare rest).1.remaining e
    simp only [prepare, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

structure Result (n : ℕ) where
  chosen : Option (Mask n)
  visits : ℕ
  closures : ℕ
  priceChecks : ℕ
  priceWork : ℕ
  closureWork : ℕ
  maskWork : ℕ

def Result.reference (r : Result n) : PriceBoundSearchWork (Edge n) :=
  ⟨⟨r.chosen.map toCut, r.visits, r.closures⟩, r.priceChecks⟩

private def keep (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (required chosen : Mask n) (incumbent : Option (Mask n)) : Bool × ℕ :=
  match incumbent with
  | none => (false, 1)
  | some best =>
    let current := StoredCorridorMaskEvaluation.score costs best
    let limit := StoredCorridorMaskedLower.lower costs A D required chosen
    let cmp := BinaryRational.le current.1 limit.1
    (cmp.1, current.2 + limit.2 + cmp.2 + 4)

private def merge (costs : Row (n*n)) (chosen : Mask n) (incumbent : Option (Mask n)) : Option (Mask n) × ℕ :=
  match incumbent with
  | none => (some chosen, 1)
  | some best =>
    let current := StoredCorridorMaskEvaluation.score costs best
    let candidate := StoredCorridorMaskEvaluation.score costs chosen
    let cmp := BinaryRational.le current.1 candidate.1
    (some (if cmp.1 then best else chosen), current.2 + candidate.2 + cmp.2 + 4)

private def fee (costs : Row (n*n)) (cut : Finset (Edge n)) : ℚ≥0 :=
  ∑ e ∈ cut, (decode (price costs e)).value

private theorem keep_value (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (required chosen : Mask n) (incumbent : Option (Mask n)) :
    (keep costs A D required chosen incumbent).1 =
      (incumbent.map toCut).any (fun best => decide (fee costs best ≤
        RationalExactEdgeOracle.firstDemandPriceBound A D (toCut required)
          (fun e => (decode (price costs e)).value) (toCut chosen))) := by
  cases incumbent with
  | none => rfl
  | some best =>
    apply Bool.eq_iff_iff.mpr
    simp only [keep, BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true,
      StoredCorridorMaskEvaluation.score_value, StoredCorridorMaskedLower.lower_value,
      Option.map_some, Option.any_some, fee]
    exact ⟨decide_eq_true, of_decide_eq_true⟩

private theorem merge_value (costs : Row (n*n)) (chosen : Mask n) (incumbent : Option (Mask n)) :
    (merge costs chosen incumbent).1.map toCut =
      (incumbent.map toCut).merge (minOn (fee costs)) (some (toCut chosen)) := by
  cases incumbent with
  | none => rfl
  | some best =>
    have cmp :
        (BinaryRational.le (StoredCorridorMaskEvaluation.score costs best).1
          (StoredCorridorMaskEvaluation.score costs chosen).1).1 = true ↔
          fee costs (toCut best) ≤ fee costs (toCut chosen) := by
      rw [BinaryRational.le_decode, RawNonnegativeRational.Code.le_eq_true,
        StoredCorridorMaskEvaluation.score_value, StoredCorridorMaskEvaluation.score_value]
      rfl
    simp only [merge, Option.map_some, Option.merge, minOn, cmp]
    split <;> rfl

def visit (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n)) (required chosen : Mask n)
    (incumbent : Option (Mask n)) : Candidates n → Result n
  | .empty =>
    let kept := keep costs A D required chosen incumbent
    let checked := incumbent.isSome.toNat
    if kept.1 then ⟨incumbent, 1, 0, checked, kept.2, 0, 0⟩
    else
      let first := StoredCorridorMaskEvaluation.check A D chosen
      if first.1 then
        let selected := merge costs chosen incumbent
        ⟨selected.1, 1, 1, checked, kept.2 + selected.2, first.2, 0⟩
      else ⟨incumbent, 1, 1, checked, kept.2, first.2, 0⟩
  | .cons edge remaining tail =>
    let kept := keep costs A D required chosen incumbent
    let checked := incumbent.isSome.toNat
    if kept.1 then ⟨incumbent, 1, 0, checked, kept.2, 0, 0⟩
    else
      let first := StoredCorridorMaskEvaluation.check A D chosen
      if first.1 then
        let selected := merge costs chosen incumbent
        ⟨selected.1, 1, 1, checked, kept.2 + selected.2, first.2, 0⟩
      else
        let total := StoredCorridorCutMask.union chosen remaining
        let last := StoredCorridorMaskEvaluation.check A D total.1
        if last.1 then
          let earlier := visit costs A D required chosen incumbent tail
          let added := StoredCorridorCutMask.addEdge chosen edge
          let later := visit costs A D required added.1 earlier.chosen tail
          ⟨later.chosen, 1 + earlier.visits + later.visits, 2 + earlier.closures + later.closures,
            checked + earlier.priceChecks + later.priceChecks, kept.2 + earlier.priceWork + later.priceWork,
            first.2 + last.2 + earlier.closureWork + later.closureWork,
            total.2 + added.2 + earlier.maskWork + later.maskWork⟩
        else ⟨incumbent, 1, 2, checked, kept.2, first.2 + last.2, total.2⟩

private theorem reference_nil (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (required chosen : Mask n) (incumbent : Option (Mask n)) :
    priceBoundCutWork (RationalExactEdgeOracle.corridorFeasible A D) (fee costs)
      (RationalExactEdgeOracle.firstDemandPriceBound A D (toCut required)
        (fun e => (decode (price costs e)).value)) (toCut chosen) (incumbent.map toCut) [] =
    if (keep costs A D required chosen incumbent).1 then
      ⟨⟨incumbent.map toCut, 1, 0⟩, incumbent.isSome.toNat⟩
    else if RationalExactEdgeOracle.corridorFeasible A D (toCut chosen) then
      ⟨⟨(incumbent.map toCut).merge (minOn (fee costs)) (some (toCut chosen)), 1, 1⟩, incumbent.isSome.toNat⟩
    else ⟨⟨incumbent.map toCut, 1, 1⟩, incumbent.isSome.toNat⟩ := by
  rw [keep_value, priceBoundCutWork, Option.isSome_map]
  rfl

private theorem reference_cons (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (required chosen : Mask n) (incumbent : Option (Mask n)) (edge : Edge n) (rest : List (Edge n)) :
    let accept := RationalExactEdgeOracle.corridorFeasible A D
    let ref := priceBoundCutWork accept (fee costs)
      (RationalExactEdgeOracle.firstDemandPriceBound A D (toCut required)
        (fun e => (decode (price costs e)).value))
    ref (toCut chosen) (incumbent.map toCut) (edge :: rest) =
    if (keep costs A D required chosen incumbent).1 then
      ⟨⟨incumbent.map toCut, 1, 0⟩, incumbent.isSome.toNat⟩
    else if accept (toCut chosen) then
      ⟨⟨(incumbent.map toCut).merge (minOn (fee costs)) (some (toCut chosen)), 1, 1⟩, incumbent.isSome.toNat⟩
    else if accept (toCut chosen ∪ (edge :: rest).toFinset) then
      let earlier := ref (toCut chosen) (incumbent.map toCut) rest
      let later := ref (insert edge (toCut chosen)) earlier.result rest
      ⟨⟨later.result, 1+earlier.visits+later.visits, 2+earlier.closureChecks+later.closureChecks⟩,
        incumbent.isSome.toNat+earlier.priceChecks+later.priceChecks⟩
    else ⟨⟨incumbent.map toCut, 1, 2⟩, incumbent.isSome.toNat⟩ := by
  dsimp only
  rw [keep_value, priceBoundCutWork, Option.isSome_map]
  rfl

theorem visit_refines (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (required chosen : Mask n) (incumbent : Option (Mask n)) (candidates : Candidates n)
    (valid : candidates.valid) :
    (visit costs A D required chosen incumbent candidates).reference =
      priceBoundCutWork (RationalExactEdgeOracle.corridorFeasible A D) (fee costs)
        (RationalExactEdgeOracle.firstDemandPriceBound A D (toCut required)
          (fun e => (decode (price costs e)).value))
        (toCut chosen) (incumbent.map toCut) candidates.edges := by
  induction candidates generalizing chosen incumbent with
  | empty =>
    simp only [visit, Candidates.edges, reference_nil, StoredCorridorMaskEvaluation.check_value]
    split
    · cases incumbent <;> rfl
    · split
      · simp only [Result.reference, merge_value]
      · cases incumbent <;> rfl
  | cons edge remaining tail ih =>
    have ⟨whole, tailCorrect⟩ := valid
    simp only [visit, Candidates.edges, reference_cons,
      StoredCorridorMaskEvaluation.check_value, StoredCorridorCutMask.union_cut, whole]
    split
    · cases incumbent <;> rfl
    · split
      · simp only [Result.reference, merge_value]
      · split
        · have earlier := ih chosen incumbent tailCorrect
          have later := ih (StoredCorridorCutMask.addEdge chosen edge).1
            (visit costs A D required chosen incumbent tail).chosen tailCorrect
          rw [StoredCorridorCutMask.addEdge_cut] at later
          have earlierResult : (visit costs A D required chosen incumbent tail).reference.result =
              (visit costs A D required chosen incumbent tail).chosen.map toCut := rfl
          rw [← earlier, earlierResult, ← later]
          rfl
        · cases incumbent <;> rfl

private theorem scoreFits (costs : Row (n*n)) (mask : Mask n) {width : ℕ} (positive : 1 ≤ width)
    (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    StoredBounded (StoredCorridorMaskEvaluation.score costs mask).1 (lowerWidth n width) ∧
      (StoredCorridorMaskEvaluation.score costs mask).2 ≤ BinaryFractionalRows.sumBound (n*n) width := by
  obtain ⟨wordFit, paid⟩ := StoredCorridorMaskEvaluation.score_bounds costs mask positive fit
  exact ⟨BinaryFractionalWalkBounds.stored_mono wordFit (by unfold lowerWidth; omega), paid⟩

private def keepBudget (n width : ℕ) : ℕ :=
  BinaryFractionalRows.sumBound (n*n) width + StoredCorridorMaskedLower.lowerBudget n width +
    2048*(lowerWidth n width+1)^2 + 4

private def mergeBudget (n width : ℕ) : ℕ :=
  2 * BinaryFractionalRows.sumBound (n*n) width + 2048*(lowerWidth n width+1)^2 + 4

private theorem keep_paid (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (required chosen : Mask n) (best : Option (Mask n)) {width : ℕ} (positive : 1 ≤ width)
    (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    (keep costs A D required chosen best).2 ≤ keepBudget n width := by
  cases best with
  | none => simp [keep, keepBudget]
  | some stored =>
    obtain ⟨scoreFit, scorePaid⟩ := scoreFits costs stored positive fit
    obtain ⟨lowerFit, lowerPaid⟩ := StoredCorridorMaskedLower.lower_bounds costs A D required chosen positive fit
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add scorePaid lowerPaid)
      (BinaryRational.le_charge scoreFit lowerFit)) 4

private theorem merge_paid (costs : Row (n*n)) (chosen : Mask n) (best : Option (Mask n))
    {width : ℕ} (positive : 1 ≤ width) (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    (merge costs chosen best).2 ≤ mergeBudget n width := by
  cases best with
  | none => simp [merge, mergeBudget]
  | some stored =>
    obtain ⟨firstFit, firstPaid⟩ := scoreFits costs stored positive fit
    obtain ⟨lastFit, lastPaid⟩ := scoreFits costs chosen positive fit
    have comparePaid := BinaryRational.le_charge firstFit lastFit
    simp only [merge, mergeBudget]
    omega

def priceNodeBudget (n width : ℕ) : ℕ := keepBudget n width + mergeBudget n width

def maskNodeBudget (n : ℕ) : ℕ := (n*n*15 + arrayBound (n*n)) + StoredCorridorCutMask.addEdgeBudget n

theorem visit_paid (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (required chosen : Mask n) (best : Option (Mask n)) (candidates : Candidates n)
    {width : ℕ} (positive : 1 ≤ width) (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    let result := visit costs A D required chosen best candidates
    result.priceWork ≤ result.visits * priceNodeBudget n width ∧
      result.closureWork ≤ result.closures * StoredCorridorMaskEvaluation.checkBudget n D.length ∧
      result.maskWork ≤ result.visits * maskNodeBudget n := by
  induction candidates generalizing chosen best with
  | empty =>
    have kept := keep_paid costs A D required chosen best positive fit
    have merged := merge_paid costs chosen best positive fit
    have first := StoredCorridorMaskEvaluation.check_paid A D chosen
    simp only [visit]
    split
    · exact ⟨by simp only [priceNodeBudget, Nat.one_mul]; omega, by simp, by simp⟩
    · split
      · exact ⟨by simp only [priceNodeBudget, Nat.one_mul]; omega, by simpa using first, by simp⟩
      · exact ⟨by simp only [priceNodeBudget, Nat.one_mul]; omega, by simpa using first, by simp⟩
  | cons edge remaining tail ih =>
    have kept := keep_paid costs A D required chosen best positive fit
    have merged := merge_paid costs chosen best positive fit
    have first := StoredCorridorMaskEvaluation.check_paid A D chosen
    have last := StoredCorridorMaskEvaluation.check_paid A D (StoredCorridorCutMask.union chosen remaining).1
    have joined := StoredCorridorCutMask.union_paid chosen remaining
    have added := StoredCorridorCutMask.addEdge_paid chosen edge
    simp only [visit]
    split
    · exact ⟨by simp only [priceNodeBudget, Nat.one_mul]; omega, by simp, by simp⟩
    · split
      · exact ⟨by simp only [priceNodeBudget, Nat.one_mul]; omega, by simpa using first, by simp⟩
      · split
        · obtain ⟨p₁, c₁, m₁⟩ := ih chosen best
          obtain ⟨p₂, c₂, m₂⟩ := ih (StoredCorridorCutMask.addEdge chosen edge).1
            (visit costs A D required chosen best tail).chosen
          constructor
          · simp only [Nat.add_mul, Nat.one_mul, priceNodeBudget] at *
            omega
          · constructor
            · simp only [Nat.add_mul, Nat.mul_comm 2, Nat.mul_two]
              omega
            · simp only [Nat.add_mul, Nat.one_mul, maskNodeBudget] at *
              omega
        · exact ⟨by simp only [priceNodeBudget, Nat.one_mul]; omega,
            by simp only [Nat.mul_comm 2, Nat.mul_two]; omega,
            by simp only [Nat.one_mul, maskNodeBudget]; omega⟩

end DirectedFlowCutGap.StoredCorridorMaskedSearch
