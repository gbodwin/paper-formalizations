import DirectedFlowCutGap.StoredCorridorScore

namespace DirectedFlowCutGap.StoredCorridorTree

open scoped NNRat BigOperators
open BinaryRational (Fraction decode StoredBounded)
open RationalExactEdgeOracle (PriceBoundSearchWork priceBoundCutWork)

variable {E : Type} [DecidableEq E]

abbrev Metered (E : Type) := Finset E → Fraction × ℕ

private def canKeep (fee lower : Metered E) (chosen : Finset E) (incumbent : Option (Finset E)) :
    Bool × ℕ :=
  match incumbent with
  | none => (false, 1)
  | some best =>
    let first := fee best
    let second := lower chosen
    let test := BinaryRational.le first.1 second.1
    (test.1, first.2 + second.2 + test.2 + 4)

omit [DecidableEq E] in
private theorem canKeep_value (fee lower : Metered E) (chosen : Finset E) (incumbent : Option (Finset E)) :
    (canKeep fee lower chosen incumbent).1 =
      incumbent.any (fun best => decide ((decode (fee best).1).value ≤ (decode (lower chosen).1).value)) := by
  cases incumbent with
  | none => rfl
  | some best =>
    change (BinaryRational.le (fee best).1 (lower chosen).1).1 = _
    rw [BinaryRational.le_decode]
    apply Bool.eq_iff_iff.mpr
    simp only [Option.any_some, decide_eq_true_eq, RawNonnegativeRational.Code.le_eq_true]

private def merge (fee : Metered E) (chosen : Finset E)
    (incumbent : Option (Finset E)) : Option (Finset E) × ℕ :=
  match incumbent with
  | none => (some chosen, 1)
  | some best =>
    let first := fee best
    let second := fee chosen
    let test := BinaryRational.le first.1 second.1
    (some (if test.1 then best else chosen), first.2 + second.2 + test.2 + 4)

omit [DecidableEq E] in
private theorem merge_value (fee : Metered E) (chosen : Finset E) (incumbent : Option (Finset E)) :
    (merge fee chosen incumbent).1 =
      incumbent.merge (minOn (fun x => (decode (fee x).1).value)) (some chosen) := by
  cases incumbent with
  | none => rfl
  | some best =>
    simp [merge, Option.merge, minOn]

def visit (accept : Finset E → Bool) (fee lower : Metered E)
    (chosen : Finset E) (incumbent : Option (Finset E)) :
    List E → PriceBoundSearchWork E × ℕ
  | [] =>
    let kept := canKeep fee lower chosen incumbent
    let checked := incumbent.isSome.toNat
    if kept.1 then (⟨⟨incumbent,1,0⟩,checked⟩, kept.2)
    else if accept chosen then
      let selected := merge fee chosen incumbent
      (⟨⟨selected.1,1,1⟩,checked⟩, kept.2 + selected.2)
    else (⟨⟨incumbent,1,1⟩,checked⟩, kept.2)
  | a :: rest =>
    let kept := canKeep fee lower chosen incumbent
    let checked := incumbent.isSome.toNat
    if kept.1 then (⟨⟨incumbent,1,0⟩,checked⟩, kept.2)
    else if accept chosen then
      let selected := merge fee chosen incumbent
      (⟨⟨selected.1,1,1⟩,checked⟩, kept.2 + selected.2)
    else if accept (chosen ∪ (a :: rest).toFinset) then
      let earlier := visit accept fee lower chosen incumbent rest
      let later := visit accept fee lower (insert a chosen) earlier.1.result rest
      (⟨⟨later.1.result,1+earlier.1.visits+later.1.visits,2+earlier.1.closureChecks+later.1.closureChecks⟩,
        checked+earlier.1.priceChecks+later.1.priceChecks⟩, kept.2 + earlier.2 + later.2)
    else (⟨⟨incumbent,1,2⟩,checked⟩, kept.2)

private theorem reference_nil (accept : Finset E → Bool) (fee lower : Metered E)
    (chosen : Finset E) (incumbent : Option (Finset E)) :
    priceBoundCutWork accept (fun x => (decode (fee x).1).value)
      (fun x => (decode (lower x).1).value) chosen incumbent [] =
    if (canKeep fee lower chosen incumbent).1 then
      ⟨⟨incumbent,1,0⟩,incumbent.isSome.toNat⟩
    else if accept chosen then
      ⟨⟨incumbent.merge (minOn (fun x => (decode (fee x).1).value)) (some chosen),1,1⟩,incumbent.isSome.toNat⟩
    else ⟨⟨incumbent,1,1⟩,incumbent.isSome.toNat⟩ := by
  rw [canKeep_value, priceBoundCutWork]
  rfl

private theorem reference_cons (accept : Finset E → Bool) (fee lower : Metered E)
    (chosen : Finset E) (incumbent : Option (Finset E)) (a : E) (rest : List E) :
    let reference := priceBoundCutWork accept (fun x => (decode (fee x).1).value)
      (fun x => (decode (lower x).1).value)
    reference chosen incumbent (a::rest) =
    if (canKeep fee lower chosen incumbent).1 then
      ⟨⟨incumbent,1,0⟩,incumbent.isSome.toNat⟩
    else if accept chosen then
      ⟨⟨incumbent.merge (minOn (fun x => (decode (fee x).1).value)) (some chosen),1,1⟩,incumbent.isSome.toNat⟩
    else if accept (chosen ∪ (a::rest).toFinset) then
      let earlier := reference chosen incumbent rest
      let later := reference (insert a chosen) earlier.result rest
      ⟨⟨later.result,1+earlier.visits+later.visits,2+earlier.closureChecks+later.closureChecks⟩,
        incumbent.isSome.toNat+earlier.priceChecks+later.priceChecks⟩
    else ⟨⟨incumbent,1,2⟩,incumbent.isSome.toNat⟩ := by
  dsimp only
  rw [canKeep_value, priceBoundCutWork]
  rfl

theorem visit_refines (accept : Finset E → Bool) (fee lower : Metered E)
    (chosen : Finset E) (incumbent : Option (Finset E)) (arcs : List E) :
    (visit accept fee lower chosen incumbent arcs).1 =
      priceBoundCutWork accept (fun x => (decode (fee x).1).value)
        (fun x => (decode (lower x).1).value) chosen incumbent arcs := by
  induction arcs generalizing chosen incumbent with
  | nil =>
    simp only [visit, reference_nil accept fee lower, merge_value]
    split <;> (try split) <;> rfl
  | cons a rest ih =>
    simp only [visit, reference_cons accept fee lower, merge_value]
    split
    · rfl
    · split
      · rfl
      · split
        · rw [ih, ih]
        · rfl

omit [DecidableEq E] in
private theorem canKeep_bound (fee lower : Metered E) (chosen : Finset E) (incumbent : Option (Finset E))
    {width scoreFee lowerFee : ℕ}
    (feeFit : ∀ x, StoredBounded (fee x).1 width ∧ (fee x).2 ≤ scoreFee)
    (lowerFit : ∀ x, StoredBounded (lower x).1 width ∧ (lower x).2 ≤ lowerFee) :
    (canKeep fee lower chosen incumbent).2 ≤ scoreFee + lowerFee + 2048*(width+1)^2+4 := by
  cases incumbent with
  | none => unfold canKeep; dsimp only; omega
  | some best =>
    unfold canKeep
    dsimp only
    have first := (feeFit best).2
    have second := (lowerFit chosen).2
    have compare := BinaryRational.le_charge (feeFit best).1 (lowerFit chosen).1
    omega

omit [DecidableEq E] in
private theorem merge_bound (fee : Metered E) (chosen : Finset E) (incumbent : Option (Finset E))
    {width scoreFee : ℕ} (fit : ∀ x, StoredBounded (fee x).1 width ∧ (fee x).2 ≤ scoreFee) :
    (merge fee chosen incumbent).2 ≤ 2*scoreFee + 2048*(width+1)^2+4 := by
  cases incumbent with
  | none => unfold merge; dsimp only; omega
  | some best =>
    unfold merge
    dsimp only
    have first := (fit best).2
    have second := (fit chosen).2
    have compare := BinaryRational.le_charge (fit best).1 (fit chosen).1
    omega

def nodeBudget (width scoreFee lowerFee : ℕ) : ℕ :=
  (scoreFee + lowerFee + 2048*(width+1)^2+4) + (2*scoreFee + 2048*(width+1)^2+4)

theorem visit_price_work_le (accept : Finset E → Bool) (fee lower : Metered E)
    (chosen : Finset E) (incumbent : Option (Finset E)) (arcs : List E)
    {width scoreFee lowerFee : ℕ}
    (feeFit : ∀ x, StoredBounded (fee x).1 width ∧ (fee x).2 ≤ scoreFee)
    (lowerFit : ∀ x, StoredBounded (lower x).1 width ∧ (lower x).2 ≤ lowerFee) :
    let reached := visit accept fee lower chosen incumbent arcs
    reached.2 ≤ reached.1.visits * nodeBudget width scoreFee lowerFee := by
  let C := nodeBudget width scoreFee lowerFee
  have kBound (cut : Finset E) (best : Option (Finset E)) : (canKeep fee lower cut best).2 ≤ C :=
    (canKeep_bound fee lower cut best feeFit lowerFit).trans (Nat.le_add_right _ _)
  have bothBound (cut : Finset E) (best : Option (Finset E)) :
      (canKeep fee lower cut best).2 + (merge fee cut best).2 ≤ C :=
    Nat.add_le_add (canKeep_bound fee lower cut best feeFit lowerFit) (merge_bound fee cut best feeFit)
  induction arcs generalizing chosen incumbent with
  | nil =>
    simp only [visit]
    split
    · simpa only [Nat.one_mul] using kBound chosen incumbent
    · split
      · simpa only [Nat.one_mul] using bothBound chosen incumbent
      · simpa only [Nat.one_mul] using kBound chosen incumbent
  | cons a rest ih =>
    simp only [visit]
    split
    · simpa only [Nat.one_mul] using kBound chosen incumbent
    · split
      · simpa only [Nat.one_mul] using bothBound chosen incumbent
      · split
        · let earlier := visit accept fee lower chosen incumbent rest
          let later := visit accept fee lower (insert a chosen) earlier.1.result rest
          have b1 : earlier.2 ≤ earlier.1.visits*C := ih chosen incumbent
          have b2 : later.2 ≤ later.1.visits*C := ih _ _
          change (canKeep fee lower chosen incumbent).2 + earlier.2 + later.2 ≤
            (1 + earlier.1.visits + later.1.visits)*C
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add (Nat.add_le_add (kBound chosen incumbent) b1) b2
        · simpa only [Nat.one_mul] using kBound chosen incumbent

open BinaryFractionalWalkOracle (Adjacency)
open BinaryFractionalRows (Row get)
open RationalExactEdgeOracle (Edge directDemandArcs allowedCorridorArcs firstDemandPriceBound)

variable {n : ℕ}

def corridor (accept : Finset (Edge n) → Bool) (costs : Row (n*n))
    (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    PriceBoundSearchWork (Edge n) × ℕ :=
  visit accept (StoredCorridorScore.score costs)
    (StoredCorridorScore.lower costs A D (directDemandArcs A D)) ∅ none (allowedCorridorArcs A D avoid).reverse

theorem corridor_refines (accept : Finset (Edge n) → Bool) (costs : Row (n*n))
    (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    let price := fun e => (decode (StoredCorridorScore.price costs e)).value
    (corridor accept costs A D avoid).1 =
      priceBoundCutWork accept (fun cut => ∑ e ∈ cut, price e)
        (firstDemandPriceBound A D (directDemandArcs A D) price) ∅ none (allowedCorridorArcs A D avoid).reverse := by
  simp only [corridor, visit_refines, StoredCorridorScore.score_value, StoredCorridorScore.lower_value]

theorem corridor_price_work_le (accept : Finset (Edge n) → Bool) (costs : Row (n*n))
    (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) {width : ℕ}
    (pos : 1 ≤ width) (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    (corridor accept costs A D avoid).2 ≤
      (corridor accept costs A D avoid).1.visits * nodeBudget (StoredCorridorScore.lowerWidth n width)
        (StoredCorridorScore.scoreBound n width) (StoredCorridorScore.lowerBound n width) := by
  unfold corridor
  apply visit_price_work_le
  · intro cut
    obtain ⟨word, paid⟩ := StoredCorridorScore.score_bounds costs cut pos fit
    have fits : n*n*(width+1)+1 ≤ StoredCorridorScore.lowerWidth n width := by
      unfold StoredCorridorScore.lowerWidth
      omega
    exact ⟨BinaryFractionalWalkBounds.stored_mono word fits, paid⟩
  · intro cut
    exact StoredCorridorScore.lower_bounds costs A D _ cut pos fit

def execute (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n)) :
    PriceBoundSearchWork (Edge n) × ℕ :=
  corridor (RationalExactEdgeOracle.corridorFeasible A D) costs A D avoid

theorem execute_refines (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) :
    (execute costs A D avoid).1 =
      RationalExactEdgeOracle.corridorSearchWork A D avoid
        (fun e => (decode (StoredCorridorScore.price costs e)).value) := by
  rw [RationalExactEdgeOracle.corridorSearchWork_eq]
  exact corridor_refines _ costs A D avoid

theorem execute_price_work_le (costs : Row (n*n)) (A : Adjacency n) (D : List (Edge n))
    (avoid : Finset (Edge n)) {width : ℕ}
    (pos : 1 ≤ width) (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    (execute costs A D avoid).2 ≤ (execute costs A D avoid).1.visits *
      nodeBudget (StoredCorridorScore.lowerWidth n width)
        (StoredCorridorScore.scoreBound n width) (StoredCorridorScore.lowerBound n width) :=
  corridor_price_work_le _ costs A D avoid pos fit

end DirectedFlowCutGap.StoredCorridorTree
