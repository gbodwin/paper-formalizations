import DirectedFlowCutGap.RationalTightSystemWidths

/-! Find a rational budget threshold for one strict linear condition in a
bounded rational polytope. The flag records whether equality is feasible. -/
namespace DirectedFlowCutGap.RationalStrictBudget

open RationalFourierMotzkin
open RationalFacetCandidates (boundedCandidates boundedCandidates_subset candidates_sound)

structure Threshold where
  value : ℚ
  includesEndpoint : Bool
  deriving Repr, DecidableEq

def Threshold.admits (threshold : Threshold) (budget : ℝ) : Prop :=
  (threshold.value : ℝ) < budget ∨ threshold.includesEndpoint = true ∧ (threshold.value : ℝ) = budget

def objective {n : Nat} {K : Type*} [Field K] (coeff : Fin n → ℚ) (x : Fin n → K) : K :=
  ∑ i, (coeff i : K) * x i

private theorem objective_cast {n : Nat} (coeff x : Fin n → ℚ) :
    (objective (K := ℚ) coeff x : ℝ) = objective coeff (fun i => (x i : ℝ)) := by
  change (↑(∑ i, coeff i * x i) : ℝ) = ∑ i, (coeff i : ℝ) * (x i : ℝ)
  simp only [Rat.cast_sum, Rat.cast_mul]

def minimize {n : Nat} (rows : List (Row n)) (coeff : Fin n → ℚ) : Option ℚ :=
  ((boundedCandidates rows).map (objective coeff)).min?

private theorem minimize_attained {n : Nat} {rows : List (Row n)} {coeff : Fin n → ℚ} {minimum : ℚ}
    (computed : minimize rows coeff = some minimum) :
    ∃ x : Fin n → ℝ, Satisfies rows x ∧ objective coeff x = (minimum : ℝ) := by
  obtain ⟨q, listed, exactPrice⟩ := List.mem_map.mp (List.min?_eq_some_iff.mp computed).1
  refine ⟨fun i => q i, rational_to_real _ _ (candidates_sound _ _ (boundedCandidates_subset rows listed)), ?_⟩
  rw [← objective_cast, exactPrice]

private theorem minimize_lower {n : Nat} {rows : List (Row n)} (coeff : Fin n → ℚ) {x : Fin n → ℝ}
    (U : ℝ) (valid : Satisfies rows x) (boxed : ∀ z : Fin n → ℝ, Satisfies rows z → ∀ i, -U ≤ z i ∧ z i ≤ U) :
    ∃ minimum : ℚ, minimize rows coeff = some minimum ∧ (minimum : ℝ) ≤ objective coeff x := by
  obtain ⟨q, listed, lower⟩ := RationalFacetCandidates.boundedCandidates_minimize rows
    (fun i => (coeff i : ℝ)) x U boxed valid
  have found : objective coeff q ∈ (boundedCandidates rows).map (objective coeff) :=
    List.mem_map.mpr ⟨q, listed, rfl⟩
  cases computed : minimize rows coeff with
  | none => exact (List.not_mem_nil ((List.min?_eq_none_iff.mp computed) ▸ found)).elim
  | some result =>
    have ordered : result ≤ objective coeff q := (List.min?_eq_some_iff.mp computed).2 _ found
    have realOrder : (result : ℝ) ≤ (objective (K := ℚ) coeff q : ℝ) := by exact_mod_cast ordered
    rw [objective_cast] at realOrder
    exact ⟨result, rfl, realOrder.trans lower⟩

private def enforce {n : Nat} (coeff : Fin n → ℚ) (limit : ℚ) : Row n :=
  ⟨fun i => -(coeff i), limit⟩

private theorem enforce_iff {n : Nat} (coeff : Fin n → ℚ) (limit : ℚ) (rows : List (Row n)) (x : Fin n → ℝ) :
    Satisfies (enforce coeff limit :: rows) x ↔ objective coeff x ≤ (limit : ℝ) ∧ Satisfies rows x := by
  have first : (enforce coeff limit).eval x = (limit : ℝ) - objective coeff x := by
    simp only [enforce, Row.eval, objective, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  simp only [Satisfies, List.forall_mem_cons, first, sub_nonneg]

private theorem enforce_box {n : Nat} (coeff : Fin n → ℚ) (limit : ℚ) {rows : List (Row n)} {U : ℝ}
    (boxed : ∀ z : Fin n → ℝ, Satisfies rows z → ∀ i, -U ≤ z i ∧ z i ≤ U) :
    ∀ z : Fin n → ℝ, Satisfies (enforce coeff limit :: rows) z → ∀ i, -U ≤ z i ∧ z i ≤ U :=
  fun z valid => boxed z ((enforce_iff coeff limit rows z).mp valid).2

/-- Find the smallest budget in the closure of the strictly feasible set,
and check feasibility separately at that budget. -/
def threshold {n : Nat} (rows : List (Row n)) (mass price : Fin n → ℚ) (limit : ℚ) : Option Threshold := do
  let first ← minimize rows price
  if first < limit then
    let closed := enforce price limit :: rows
    let boundary ← minimize closed mass
    let there ← minimize (enforce mass boundary :: closed) price
    return ⟨boundary, decide (there < limit)⟩
  else none

private def mix {n : Nat} (t : ℝ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (1 - t) * x i + t * y i

private theorem objective_mix {n : Nat} (coeff : Fin n → ℚ) (t : ℝ) (x y : Fin n → ℝ) :
    objective coeff (mix t x y) = (1 - t) * objective coeff x + t * objective coeff y := by
  unfold objective mix
  calc
    _ = ∑ i, ((1 - t) * ((coeff i : ℝ) * x i) + t * ((coeff i : ℝ) * y i)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

private theorem mix_feasible {n : Nat} {rows : List (Row n)} {x y : Fin n → ℝ}
    (hx : Satisfies rows x) (hy : Satisfies rows y) {t : ℝ} (low : 0 ≤ t) (high : t ≤ 1) :
    Satisfies rows (mix t x y) := by
  intro row listed
  have combination : row.eval (mix t x y) = (1 - t) * row.eval x + t * row.eval y := by
    change (row.constant : ℝ) + objective row.coeff (mix t x y) =
      (1 - t) * ((row.constant : ℝ) + objective row.coeff x) + t * ((row.constant : ℝ) + objective row.coeff y)
    rw [objective_mix]
    ring
  rw [combination]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr high) (hx row listed)) (mul_nonneg low (hy row listed))

private theorem feasible_above {n : Nat} {rows : List (Row n)} {x y : Fin n → ℝ}
    (mass price : Fin n → ℚ) {budget limit : ℝ} (hx : Satisfies rows x) (hy : Satisfies rows y)
    (small : objective mass x < budget) (closed : objective price x ≤ limit) (opened : objective price y < limit) :
    ∃ z, Satisfies rows z ∧ objective price z < limit ∧ objective mass z ≤ budget := by
  by_cases fits : objective mass y ≤ budget
  · exact ⟨y, hy, opened, fits⟩
  let delta := objective mass y - objective mass x
  let t := (budget - objective mass x) / delta
  have growth : 0 < delta := by unfold delta; linarith [lt_of_not_ge fits]
  have positive : 0 < t := div_pos (sub_pos.mpr small) growth
  have below : t ≤ 1 := (div_le_one growth).mpr (by unfold delta; linarith [lt_of_not_ge fits])
  have affine : t * delta = budget - objective mass x := div_mul_cancel₀ _ growth.ne'
  refine ⟨mix t x y, mix_feasible hx hy positive.le below, ?_, ?_⟩
  · rw [objective_mix]
    have low := mul_le_mul_of_nonneg_left closed (sub_nonneg.mpr below)
    have high := mul_lt_mul_of_pos_left opened positive
    calc
      _ < (1 - t) * limit + t * limit := add_lt_add_of_le_of_lt low high
      _ = _ := by ring
  · rw [objective_mix]
    unfold delta at affine
    nlinarith only [affine]

theorem threshold_correct {n : Nat} (rows : List (Row n)) (mass price : Fin n → ℚ) (limit : ℚ)
    (U : ℝ) (boxed : ∀ z : Fin n → ℝ, Satisfies rows z → ∀ i, -U ≤ z i ∧ z i ≤ U) (budget : ℝ) :
    (∃ bound, threshold rows mass price limit = some bound ∧ bound.admits budget) ↔
      ∃ z, Satisfies rows z ∧ objective price z < (limit : ℝ) ∧ objective mass z ≤ budget := by
  classical
  cases first : minimize rows price with
  | none =>
    constructor
    · simp [threshold, first]
    · rintro ⟨z, good, _, _⟩
      obtain ⟨_, lower, _⟩ := minimize_lower price U good boxed
      rw [first] at lower
      contradiction
  | some firstValue =>
    by_cases active : firstValue < limit
    · obtain ⟨strict, validStrict, strictPrice⟩ := minimize_attained first
      have strictBelow : objective price strict < (limit : ℝ) := by rw [strictPrice]; exact_mod_cast active
      let closed := enforce price limit :: rows
      have closedBox := enforce_box price limit boxed
      have strictClosed : Satisfies closed strict := (enforce_iff price limit rows strict).mpr ⟨strictBelow.le, validStrict⟩
      obtain ⟨boundary, foundBoundary, _⟩ := minimize_lower mass U strictClosed closedBox
      obtain ⟨limitPoint, inside, atBoundary⟩ := minimize_attained foundBoundary
      obtain ⟨atClosed, atValid⟩ := (enforce_iff price limit rows limitPoint).mp inside
      let face := enforce mass boundary :: closed
      have faceBox := enforce_box mass boundary closedBox
      have atFace : Satisfies face limitPoint :=
        (enforce_iff mass boundary closed limitPoint).mpr ⟨atBoundary.le, inside⟩
      obtain ⟨there, foundThere, _⟩ := minimize_lower price U atFace faceBox
      have result : threshold rows mass price limit = some ⟨boundary, decide (there < limit)⟩ := by
        simp [threshold, first, active, foundBoundary, foundThere, closed, face]
      constructor
      · rintro ⟨bound, exactBound, above | ⟨attained, equal⟩⟩
        · have same := Option.some.inj (result.symm.trans exactBound)
          subst bound
          exact feasible_above mass price atValid validStrict (atBoundary.trans_lt above) atClosed strictBelow
        · have same := Option.some.inj (result.symm.trans exactBound)
          subst bound
          obtain ⟨x, valid, paid⟩ := minimize_attained foundThere
          obtain ⟨fits, meet⟩ := (enforce_iff mass boundary closed x).mp valid
          have below : there < limit := of_decide_eq_true attained
          exact ⟨x, ((enforce_iff price limit rows x).mp meet).2,
            paid.trans_lt (by exact_mod_cast below), fits.trans_eq equal⟩
      · rintro ⟨x, valid, paid, fits⟩
        refine ⟨_, result, ?_⟩
        have closedX : Satisfies closed x := (enforce_iff price limit rows x).mpr ⟨paid.le, valid⟩
        obtain ⟨observed, eq, lower⟩ := minimize_lower mass U closedX closedBox
        have same := Option.some.inj (foundBoundary.symm.trans eq)
        subst observed
        by_cases slack : (boundary : ℝ) < budget
        · exact Or.inl slack
        · have equal : (boundary : ℝ) = budget := le_antisymm (lower.trans fits) (le_of_not_gt slack)
          have faceX : Satisfies face x := (enforce_iff mass boundary closed x).mpr ⟨fits.trans_eq equal.symm, closedX⟩
          obtain ⟨observed, eq, cost⟩ := minimize_lower price U faceX faceBox
          have same := Option.some.inj (foundThere.symm.trans eq)
          subst observed
          exact Or.inr ⟨decide_eq_true (by exact_mod_cast cost.trans_lt paid), equal⟩
    · constructor
      · simp [threshold, first, active]
      · rintro ⟨z, valid, paid, _⟩
        obtain ⟨observed, eq, lower⟩ := minimize_lower price U valid boxed
        have same := Option.some.inj (first.symm.trans eq)
        subst observed
        exact (active (by exact_mod_cast lower.trans_lt paid)).elim

private theorem threshold_boundary {n : Nat} (rows : List (Row n)) (mass price : Fin n → ℚ) (limit : ℚ)
    {t : Threshold} (found : threshold rows mass price limit = some t) :
    minimize (enforce price limit :: rows) mass = some t.value := by
  cases scan : minimize rows price with
  | none => simp [threshold, scan] at found
  | some first =>
    by_cases openPrice : first < limit
    · cases boundary : minimize (enforce price limit :: rows) mass with
      | none => simp [threshold, scan, boundary] at found
      | some b =>
        cases endpoint : minimize (enforce mass b :: enforce price limit :: rows) price with
        | none => simp [threshold, scan, boundary, endpoint] at found
        | some p =>
          have same : { value := b, includesEndpoint := decide (p < limit) } = t := by
            simpa [threshold, scan, openPrice, boundary, endpoint] using found
          rw [← same]
    · simp [threshold, scan, openPrice] at found

theorem threshold_width {n B C : Nat} (rows : List (Row n)) (mass : Fin n → ℤ)
    (price : Fin n → ℚ) (limit : ℚ) (U : ℝ)
    (boxed : ∀ z : Fin n → ℝ, Satisfies rows z → ∀ i, -U ≤ z i ∧ z i ≤ U)
    (bounds : ∀ r ∈ rows, RationalTightSystemWidths.RowBound B r)
    (extra : RationalTightSystemWidths.RowBound B ⟨fun i => -(price i), limit⟩)
    (massBound : ∀ i, (mass i).natAbs ≤ C)
    {t : Threshold} (found : threshold rows (fun i => (mass i : ℚ)) price limit = some t) :
    t.value.num.natAbs ≤ n * C * IntegralSystemWidths.determinantBound n B ∧
      t.value.den ≤ IntegralSystemWidths.determinantBound n B := by
  refine RationalTightSystemWidths.minimum_width (enforce price limit :: rows) mass U
    (enforce_box price limit boxed) ?_ massBound ?_
  · intro r listed
    rcases List.mem_cons.mp listed with rfl | there
    · exact extra
    · exact bounds r there
  · exact threshold_boundary rows (fun i => (mass i : ℚ)) price limit found

/-- A computed cutover has a witness at its boundary for the nonstrict
price constraint, even when the strict endpoint is open. -/
theorem threshold_closed_witness {n : Nat} (rows : List (Row n)) (mass price : Fin n → ℚ) (limit : ℚ)
    {t : Threshold} (found : threshold rows mass price limit = some t) :
    ∃ z : Fin n → ℝ, Satisfies rows z ∧ objective mass z = (t.value : ℝ) ∧ objective price z ≤ (limit : ℝ) := by
  obtain ⟨z, valid, massAt⟩ := minimize_attained (threshold_boundary rows mass price limit found)
  obtain ⟨priceAt, rowsAt⟩ := (enforce_iff price limit rows z).mp valid
  exact ⟨z, rowsAt, massAt, priceAt⟩

end DirectedFlowCutGap.RationalStrictBudget
