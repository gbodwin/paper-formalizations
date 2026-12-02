import DirectedFlowCutGap.RationalTightSystemWidths

/-! Normalized counterprices depend only on the finite cut family. A single
finite list of rational prices suffices for all nonnegative weight vectors. -/
namespace DirectedFlowCutGap.RationalCutPrices

open RationalFourierMotzkin
open RationalFacetCandidates (boundedCandidates boundedCandidates_subset candidates_sound)
open RationalTightSystemWidths (Fits RowBound bounded_minimizer)

def total {n : Nat} (w c : Fin n → ℝ) : ℝ := ∑ i, w i * c i

private def box {n : Nat} (i : Fin n) : List (Row n) :=
  [⟨fun j => if j = i then 1 else 0, 0⟩, ⟨fun j => if j = i then -1 else 0, 1⟩]

private def unitCut {n : Nat} (cut : Finset (Fin n)) : Row n :=
  ⟨fun i => if i ∈ cut then 1 else 0, -1⟩

private def rows {n : Nat} (cuts : List (Finset (Fin n))) : List (Row n) :=
  (List.finRange n).flatMap box ++ cuts.map unitCut

private theorem cast_ite (test : Prop) [Decidable test] (a b : ℚ) :
    ((if test then a else b : ℚ) : ℝ) = if test then (a : ℝ) else (b : ℝ) := by
  split <;> rfl

private theorem box_eval {n : Nat} (x : Fin n → ℝ) (i : Fin n) :
    (∀ r ∈ box i, 0 ≤ r.eval x) ↔ 0 ≤ x i ∧ x i ≤ 1 := by
  simp only [box, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    Row.eval, Rat.cast_zero, Rat.cast_one, zero_add, cast_ite, Rat.cast_neg, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_one_mul, ← sub_eq_add_neg, sub_nonneg]

private theorem unitCut_eval {n : Nat} (x : Fin n → ℝ) (cut : Finset (Fin n)) :
    0 ≤ (unitCut cut).eval x ↔ 1 ≤ ∑ i ∈ cut, x i := by
  have rewrite : (unitCut cut).eval x = (∑ i ∈ cut, x i) - 1 := by
    unfold unitCut Row.eval
    simp only [Rat.cast_neg, Rat.cast_one, cast_ite, Rat.cast_zero, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    simp [sub_eq_add_neg, add_comm]
  rw [rewrite, sub_nonneg]

private theorem rows_iff {n : Nat} (cuts : List (Finset (Fin n))) (x : Fin n → ℝ) :
    Satisfies (rows cuts) x ↔ (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ cut ∈ cuts, 1 ≤ ∑ i ∈ cut, x i := by
  simp only [Satisfies, rows, List.forall_mem_append, List.forall_mem_flatMap, List.mem_finRange,
    forall_true_left, List.forall_mem_map, box_eval, unitCut_eval]

def candidates {n : Nat} (cuts : List (Finset (Fin n))) : List (Fin n → ℚ) :=
  boundedCandidates (rows cuts)

def priceBound (n : Nat) : Nat := max 1 n * n.factorial

def smallCandidates {n : Nat} (cuts : List (Finset (Fin n))) : List (Fin n → ℚ) :=
  (candidates cuts).filter fun q => decide (∀ i, (q i).num.natAbs ≤ priceBound n ∧ (q i).den ≤ priceBound n)

theorem smallCandidate_width {n : Nat} {cuts : List (Finset (Fin n))} {q : Fin n → ℚ}
    (listed : q ∈ smallCandidates cuts) (i : Fin n) : Fits (priceBound n) (q i) :=
  (of_decide_eq_true (List.mem_filter.mp listed).2) i

private theorem integer_row {n : Nat} (coeff : Fin n → ℤ) (constant : ℤ)
    (small : ∀ i, (coeff i).natAbs ≤ 1) (rhs : constant.natAbs ≤ 1) :
    RowBound 1 ⟨fun i => (coeff i : ℚ), (constant : ℚ)⟩ :=
  ⟨1, coeff, -constant, by norm_num, by simp, by simp, small, by simpa only [Int.natAbs_neg] using rhs⟩

private theorem price_rows_bounded {n : Nat} (cuts : List (Finset (Fin n))) :
    ∀ r ∈ rows cuts, RowBound 1 r := by
  intro r listed
  rw [rows, List.mem_append] at listed
  rcases listed with inBox | cutRow
  · obtain ⟨i, _, there⟩ := List.mem_flatMap.mp inBox
    rcases List.mem_cons.mp there with first | second
    · subst r
      simpa [box, apply_ite] using integer_row (fun j : Fin n => if j = i then 1 else 0) 0
        (fun j => by split <;> decide) (by decide)
    · have same : r = ⟨fun j => if j = i then -1 else 0, 1⟩ := List.mem_singleton.mp second
      subst r
      simpa [apply_ite] using integer_row (fun j : Fin n => if j = i then -1 else 0) 1
        (fun j => by split <;> decide) (by decide)
  · obtain ⟨cut, _, rfl⟩ := List.mem_map.mp cutRow
    simpa [unitCut, apply_ite] using integer_row (fun i : Fin n => if i ∈ cut then 1 else 0) (-1)
      (fun i => by split <;> decide) (by decide)

theorem candidates_valid {n : Nat} {cuts : List (Finset (Fin n))} {p : Fin n → ℚ} (listed : p ∈ candidates cuts) :
    (∀ i, 0 ≤ (p i : ℝ) ∧ (p i : ℝ) ≤ 1) ∧ ∀ cut ∈ cuts, 1 ≤ ∑ i ∈ cut, (p i : ℝ) :=
  (rows_iff cuts _).mp (rational_to_real _ _ (candidates_sound _ _ (boundedCandidates_subset _ listed)))

private theorem cap_preserves {n : Nat} {x : Fin n → ℝ} (nonnegative : ∀ i, 0 ≤ x i)
    (cut : Finset (Fin n)) (enough : 1 ≤ ∑ i ∈ cut, x i) : 1 ≤ ∑ i ∈ cut, min 1 (x i) := by
  by_cases high : ∃ i ∈ cut, 1 ≤ x i
  · obtain ⟨i, present, paid⟩ := high
    exact (min_eq_left paid).ge.trans
      (Finset.single_le_sum (f := fun j => min 1 (x j)) (fun j _ => le_min zero_le_one (nonnegative j)) present)
  · apply enough.trans_eq
    exact Finset.sum_congr rfl fun i member =>
      (min_eq_right (le_of_not_ge (fun paid => high ⟨i, member, paid⟩))).symm

theorem minimize_small_normalized {n : Nat} (cuts : List (Finset (Fin n))) (w c : Fin n → ℝ)
    (weights : ∀ i, 0 ≤ w i) (prices : ∀ i, 0 ≤ c i) (normal : ∀ cut ∈ cuts, 1 ≤ ∑ i ∈ cut, c i) :
    ∃ q ∈ smallCandidates cuts, total w (fun i => (q i : ℝ)) ≤ total w c := by
  let capped (i : Fin n) := min 1 (c i)
  have inside : Satisfies (rows cuts) capped := (rows_iff cuts capped).mpr
    ⟨fun i => ⟨le_min zero_le_one (prices i), min_le_left ..⟩, fun cut member => cap_preserves prices cut (normal cut member)⟩
  have boxed (x : Fin n → ℝ) (valid : Satisfies (rows cuts) x) (i : Fin n) : -1 ≤ x i ∧ x i ≤ 1 := by
    have checked := (rows_iff cuts x).mp valid
    exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (checked.1 i).1, (checked.1 i).2⟩
  obtain ⟨q, listed, below, width⟩ := bounded_minimizer (rows cuts) w capped 1 boxed inside (price_rows_bounded cuts)
  have compact (i : Fin n) : (q i).num.natAbs ≤ priceBound n ∧ (q i).den ≤ priceBound n := by
    let unit (j : Fin n) : ℤ := if j = i then 1 else 0
    have fits (j : Fin n) : (unit j).natAbs ≤ 1 := by unfold unit; split <;> decide
    have coordinate : (∑ j, (unit j : ℚ) * q j) = q i := by
      simp [unit, apply_ite, ite_mul]
    have limits := width 1 unit fits
    dsimp only at limits
    rw [coordinate] at limits
    simp only [IntegralSystemWidths.determinantBound, one_pow, mul_one] at limits
    exact ⟨limits.1.trans (Nat.mul_le_mul_right _ (le_max_right _ _)),
      limits.2.trans (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.one_pos (by omega)))⟩
  exact ⟨q, List.mem_filter.mpr ⟨listed, decide_eq_true compact⟩,
    below.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_right ..) (weights i))⟩

theorem minimize_normalized {n : Nat} (cuts : List (Finset (Fin n))) (w c : Fin n → ℝ)
    (weights : ∀ i, 0 ≤ w i) (prices : ∀ i, 0 ≤ c i) (normal : ∀ cut ∈ cuts, 1 ≤ ∑ i ∈ cut, c i) :
    ∃ q ∈ candidates cuts, total w (fun i => (q i : ℝ)) ≤ total w c := by
  obtain ⟨q, listed, bound⟩ := minimize_small_normalized cuts w c weights prices normal
  exact ⟨q, (List.mem_filter.mp listed).1, bound⟩

private theorem positive_floor {T : Type*} (items : List T) (f : T → ℝ) (positive : ∀ a ∈ items, 0 < f a) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ items, d ≤ f a := by
  induction items with
  | nil => exact ⟨1, one_pos, fun _ h => (List.not_mem_nil h).elim⟩
  | cons first tail ih =>
    obtain ⟨d, h, minimum⟩ := ih fun a member => positive a (List.mem_cons_of_mem _ member)
    refine ⟨min (f first) d, lt_min (positive first (List.mem_cons_self ..)) h, ?_⟩
    intro a member
    rcases List.mem_cons.mp member with rfl | present
    · exact min_le_left ..
    · exact (min_le_right ..).trans (minimum a present)

/-- A price witness for failure of a factor can be chosen from a fixed list
of rational vertices of the normalized cut-price region. -/
theorem fixed_small_price_counterexample {n : Nat} (cuts : List (Finset (Fin n)))
    (w : Fin n → ℝ) (weights : ∀ i, 0 ≤ w i) {factor : ℝ} (nonnegative : 0 ≤ factor) :
    (∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ cut ∈ cuts, factor * total w c < ∑ i ∈ cut, c i) ↔
      ∃ q ∈ smallCandidates cuts, factor * total w (fun i => (q i : ℝ)) < 1 := by
  constructor
  · rintro ⟨c, hprice, gap⟩
    let charge := factor * total w c
    have dpos : 0 ≤ charge := mul_nonneg nonnegative (Finset.sum_nonneg fun i _ => mul_nonneg (weights i) (hprice i))
    obtain ⟨δ, positive, bound⟩ := positive_floor cuts (fun cut => (∑ i ∈ cut, c i) - charge)
      (fun cut present => sub_pos.mpr (gap cut present))
    let scale := charge + δ
    have scalePos : 0 < scale := add_pos_of_nonneg_of_pos dpos positive
    let c' (i : Fin n) := c i / scale
    have valid (i : Fin n) : 0 ≤ c' i := div_nonneg (hprice i) scalePos.le
    have cutBound (cut : Finset (Fin n)) (present : cut ∈ cuts) : 1 ≤ ∑ i ∈ cut, c' i := by
      simp only [c', div_eq_mul_inv, ← Finset.sum_mul]
      rw [← div_eq_mul_inv, le_div_iff₀ scalePos, one_mul]
      change charge + δ ≤ _
      have point := bound cut present
      linarith
    obtain ⟨q, listed, smaller⟩ := minimize_small_normalized cuts w c' weights valid cutBound
    have divide : factor * total w c' = charge / scale := by
      simp only [total, c', charge, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    refine ⟨q, listed, (mul_le_mul_of_nonneg_left smaller nonnegative).trans_lt ?_⟩
    rw [divide, div_lt_one scalePos]
    exact lt_add_of_pos_right _ positive
  · rintro ⟨q, listed, below⟩
    have good := candidates_valid (List.mem_filter.mp listed).1
    exact ⟨fun i => q i, fun i => (good.1 i).1, fun cut member => below.trans_le (good.2 cut member)⟩

theorem fixed_price_counterexample {n : Nat} (cuts : List (Finset (Fin n)))
    (w : Fin n → ℝ) (weights : ∀ i, 0 ≤ w i) {factor : ℝ} (nonnegative : 0 ≤ factor) :
    (∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ cut ∈ cuts, factor * total w c < ∑ i ∈ cut, c i) ↔
      ∃ q ∈ candidates cuts, factor * total w (fun i => (q i : ℝ)) < 1 := by
  constructor
  · intro witness
    obtain ⟨q, listed, below⟩ := (fixed_small_price_counterexample cuts w weights nonnegative).mp witness
    exact ⟨q, (List.mem_filter.mp listed).1, below⟩
  · rintro ⟨q, listed, below⟩
    have good := candidates_valid listed
    exact ⟨fun i => q i, fun i => (good.1 i).1, fun cut member => below.trans_le (good.2 cut member)⟩

end DirectedFlowCutGap.RationalCutPrices
