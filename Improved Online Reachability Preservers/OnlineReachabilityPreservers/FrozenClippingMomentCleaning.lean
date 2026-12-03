import OnlineReachabilityPreservers.FrozenCappedSubrowMargin

/-! Half-mass clipping bounds from ordered pairs and imbalanced budgets. -/

namespace OnlineReachabilityPreservers

open Finset

local notation "Before" => SourceAudit.BeforeIn

/-- The ordered-pair bounds can use the row family after shortening
when measuring the degrees. -/
theorem list_clipping_excess_le_of_moments {n p k L D : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k) (three : 3 ≤ k)
    (lpos : 0 < L) (dpos : 0 < D) :
    (4 * L - 2) * listLengthExcess paths L ≤ 2 * (n * n - n) ∧
    (4 * D - 2) * listDegreeExcess (fun i => (paths i).take L) D ≤
      p * p - p + 2 * ∑ i, ((paths i).take L).length := by
  refine ⟨listLengthExcess_mul_le_halfTwo paths simple free (by omega) lpos,?_⟩
  let short (i : Fin p) := (paths i).take L
  have sub (i : Fin p) : (short i).Sublist (paths i) := List.take_sublist _ _
  have shortSimple (i : Fin p) : (short i).Nodup := (sub i).nodup (simple i)
  have shortFree : HalfBridgeFree (Before short) k := by
    intro j size b earlier
    exact free size (b.mapPaths id Function.injective_id
      (fun i _ _ step => listBefore_of_sublist (simple i) (sub i) step)) earlier
  refine le_trans ?_ (listDegree_square_sub_sum_le_halfThree short shortSimple shortFree three)
  unfold listDegreeExcess
  rw [mul_sum]
  exact sum_le_sum fun _ _ => overflow_le_ordered_pairs dpos

/-- Combine the ordered vertex-pair and row-pair counts directly at the two
original widths. The row-pair count uses the shortened family. -/
theorem list_clipping_loss_at_most_half_of_moments {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k) (three : 3 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (long : p ≤ ∑ i, (paths i).length)
    (margin :
      let M := ∑ i, (paths i).length
      let A := 4 * (4 * M / p) - 2
      let B := 4 * (4 * M / n) - 2
      let K := ∑ i, ((paths i).take (4 * M / p)).length
      4 * (n * n - n) * B + 2 * (p * p - p + 2 * K) * A ≤ M * A * B) :
    let M := ∑ i, (paths i).length
    let D := 4 * M / n
    let L := 4 * M / p
    2 * (listLengthExcess paths L + listDegreeExcess (fun i => (paths i).take L) D) ≤ M := by
  let M := ∑ i, (paths i).length
  let D := 4 * M / n
  let L := 4 * M / p
  let A := 4 * L - 2
  let B := 4 * D - 2
  let X := n * n - n
  let Y := p * p - p + 2 * ∑ i, ((paths i).take L).length
  let T := listLengthExcess paths L
  let E := listDegreeExcess (fun i => (paths i).take L) D
  have lpos : 0 < L := (four_average_width hp long).1
  have dpos : 0 < D := (four_average_width hn dense).1
  have abpos : 0 < A * B := Nat.mul_pos (by dsimp [A]; omega) (by dsimp [B]; omega)
  obtain ⟨tBound,eBound⟩ := list_clipping_excess_le_of_moments paths simple free three lpos dpos
  change A * T ≤ 2 * X at tBound
  change B * E ≤ Y at eBound
  change 4 * X * B + 2 * Y * A ≤ M * A * B at margin
  change 2 * (T + E) ≤ M
  apply (Nat.mul_le_mul_left_iff abpos).mp
  calc
    _ = 2 * B * (A * T) + 2 * A * (B * E) := by ring
    _ ≤ 2 * B * (2 * X) + 2 * A * Y :=
      Nat.add_le_add (Nat.mul_le_mul_left _ tBound) (Nat.mul_le_mul_left _ eBound)
    _ = 4 * X * B + 2 * Y * A := by ring
    _ ≤ M * A * B := margin
    _ = _ := by ring

/-- Dense inputs can be tested by a polynomial in the original budgets
and incidence mass, without computing either excess. -/
theorem list_clipping_loss_at_most_half_of_dense_budgets {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) k) (three : 3 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : 8 * n ≤ ∑ i, (paths i).length)
    (long : 8 * p ≤ ∑ i, (paths i).length)
    (budget : 8 * n * p * (2 * n + p) ≤ 59 * (∑ i, (paths i).length)^2) :
    let M := ∑ i, (paths i).length
    let D := 4 * M / n
    let L := 4 * M / p
    2 * (listLengthExcess paths L + listDegreeExcess (fun i => (paths i).take L) D) ≤ M := by
  let M := ∑ i, (paths i).length
  let D := 4 * M / n
  let L := 4 * M / p
  let A := 4 * L - 2
  let B := 4 * D - 2
  let T := listLengthExcess paths L
  let E := listDegreeExcess (fun i => (paths i).take L) D
  let K := ∑ i, ((paths i).take L).length
  have retained : K ≤ M := sum_le_sum fun i _ => (List.take_sublist L (paths i)).length_le
  have mpos : 0 < M := by have := hn; change 8 * n ≤ M at dense; omega
  have lpos : 0 < L := (four_average_width hp (show p ≤ M by omega)).1
  have dpos : 0 < D := (four_average_width hn (show n ≤ M by omega)).1
  obtain ⟨tBound,eBound⟩ := list_clipping_excess_le_of_moments paths simple free three lpos dpos
  change A * T ≤ 2 * (n * n - n) at tBound
  change B * E ≤ p * p - p + 2 * K at eBound
  have roomA : 61 * M ≤ 4 * (A * p) := (dense_clipping_coefficient hp long).2
  have roomB : 61 * M ≤ 4 * (B * n) := (dense_clipping_coefficient hn dense).2
  have xBound : 61 * M * T ≤ 8 * p * (n * n) := calc
    _ ≤ (4 * (A * p)) * T := Nat.mul_le_mul_right T roomA
    _ = 4 * p * (A * T) := by ring
    _ ≤ 4 * p * (2 * (n * n - n)) := Nat.mul_le_mul_left _ tBound
    _ ≤ 4 * p * (2 * (n * n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = _ := by ring
  have yBound : 61 * M * E ≤ 4 * n * (p * p + 2 * M) := calc
    _ ≤ (4 * (B * n)) * E := Nat.mul_le_mul_right E roomB
    _ = 4 * n * (B * E) := by ring
    _ ≤ 4 * n * (p * p - p + 2 * K) := Nat.mul_le_mul_left _ eBound
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.sub_le _ _) (Nat.mul_le_mul_left _ retained))
  have small : 16 * n * M ≤ 2 * M^2 := calc
    _ = 2 * ((8 * n) * M) := by ring
    _ ≤ 2 * (M * M) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ dense)
    _ = _ := by ring
  change 2 * (T + E) ≤ M
  apply (Nat.mul_le_mul_left_iff (Nat.mul_pos (by decide : 0 < 61) mpos)).mp
  calc
    _ = 2 * (61 * M * T + 61 * M * E) := by ring
    _ ≤ 2 * (8 * p * (n * n) + 4 * n * (p * p + 2 * M)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add xBound yBound)
    _ = 8 * n * p * (2 * n + p) + 16 * n * M := by ring
    _ ≤ 59 * M^2 + 2 * M^2 := Nat.add_le_add budget small
    _ = _ := by ring

/-- At cutoff at least three the original budgets alone can certify
half-mass clipping. The low-mass branch needs no moment bound. -/
theorem regularization_list_frozen_of_polynomial_budget_half_mass {half : Bool} {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (three : 3 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (budget : 8 * n * p * (2 * n + p) ≤ 59 * (8 * max n p)^2) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible half k clean ∧
      M ≤ 8 * (∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  let M := ∑ i, (paths i).length
  have free : HalfBridgeFree (Before paths) k := by
    cases half
    · exact (show BridgeFree (Before paths) k from allowed).halfFree
    · exact allowed
  by_cases low : M ≤ 8 * max n p
  · obtain ⟨n', hn', p', hp', clean, cleanSimple, cleanFull, mass, upper, caps⟩ :=
      regularization_list_frozen_low_mass paths simple free (by omega) hn hp dense long low
    have legal : localOrderAdmissible half k clean := by cases half; exact cleanFull; exact cleanFull.halfFree
    exact ⟨n', hn', p', hp', clean, cleanSimple, legal, mass, upper, caps⟩
  have maxDense : 8 * max n p ≤ M := by omega
  have vDense : 8 * n ≤ M := (Nat.mul_le_mul_left _ (le_max_left n p)).trans maxDense
  have pDense : 8 * p ≤ M := (Nat.mul_le_mul_left _ (le_max_right n p)).trans maxDense
  have denseBudget := budget.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left maxDense 2))
  exact regularization_list_frozen_of_sequential_clipping_half_mass paths simple allowed hn hp dense long
    (list_clipping_loss_at_most_half_of_dense_budgets paths simple free three hn hp vDense pDense denseBudget)

/-- A lower bound on the aspect ratio gives a budget-only certificate
with an explicit allowance for the smaller side. -/
theorem half_mass_clipping_polynomial_budget_of_aspect {n p r : ℕ}
    (positive : 0 < r)
    (aspect : ((2 + r) * n ≤ 472 * r ∧ r * n ≤ p) ∨
      ((2 * r + 1) * p ≤ 472 * r ∧ r * p ≤ n)) :
    8 * n * p * (2 * n + p) ≤ 59 * (8 * max n p)^2 := by
  have scaled (q : ℕ) : q ≤ r * q := by simpa using Nat.mul_le_mul_right q (show 1 ≤ r by omega)
  rcases aspect with ⟨vertices,width⟩ | ⟨rows,depth⟩
  · rw [max_eq_right ((scaled n).trans width)]
    have bound : n * (2 * n + p) ≤ 472 * p := by
      apply (Nat.mul_le_mul_left_iff positive).mp
      calc
        _ = n * (2 * (r * n) + r * p) := by ring
        _ ≤ n * (2 * p + r * p) := Nat.mul_le_mul_left _ (by omega)
        _ = ((2 + r) * n) * p := by ring
        _ ≤ (472 * r) * p := Nat.mul_le_mul_right _ vertices
        _ = _ := by ring
    calc
      _ = 8 * p * (n * (2 * n + p)) := by ring
      _ ≤ 8 * p * (472 * p) := Nat.mul_le_mul_left _ bound
      _ = _ := by ring
  · rw [max_eq_left ((scaled p).trans depth)]
    have bound : p * (2 * n + p) ≤ 472 * n := by
      apply (Nat.mul_le_mul_left_iff positive).mp
      calc
        _ = p * (2 * r * n + r * p) := by ring
        _ ≤ p * (2 * r * n + n) := Nat.mul_le_mul_left _ (Nat.add_le_add_left depth _)
        _ = ((2 * r + 1) * p) * n := by ring
        _ ≤ (472 * r) * n := Nat.mul_le_mul_right _ rows
        _ = _ := by ring
    calc
      _ = 8 * n * (p * (2 * n + p)) := by ring
      _ ≤ 8 * n * (472 * n) := Nat.mul_le_mul_left _ bound
      _ = _ := by ring

/-- Two simple factor-two ranges covered by the polynomial test. -/
theorem half_mass_clipping_polynomial_budget_of_double_aspect {n p : ℕ}
    (aspect : (n ≤ 236 ∧ 2 * n ≤ p) ∨ (p ≤ 188 ∧ 2 * p ≤ n)) :
    8 * n * p * (2 * n + p) ≤ 59 * (8 * max n p)^2 := by
  apply half_mass_clipping_polynomial_budget_of_aspect (r := 2) (by decide)
  omega

/-- Feasible distinct nonempty input has the same budget-only cleaning
bound and a distinct nonempty witness. -/
theorem regularization_list_frozen_distinct_of_polynomial_budget_half_mass {half : Bool} {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible half k paths) (three : 3 ≤ k) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (budget : 8 * n * p * (2 * n + p) ≤ 59 * (8 * max n p)^2) :
    let M := ∑ i, (paths i).length
    ∃ n' ≤ n, ∃ p' ≤ p, ∃ clean : Fin p' → List (Fin n'),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      localOrderAdmissible half k clean ∧ M ≤ 8 * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean :=
  regularization_list_frozen_distinct_of_indexed (retention := 8) paths distinct (fun i => (valid i).1)
    (fun i => (valid i).2) allowed (by omega) hn hp dense (by decide)
    (fun long => regularization_list_frozen_of_polynomial_budget_half_mass paths
      (fun i => (valid i).2) allowed three hn hp dense long budget)

end OnlineReachabilityPreservers
