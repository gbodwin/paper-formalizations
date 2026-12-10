import OnlineReachabilityPreservers.HalfSixRowColumnPairs

/-! Keep one class of a product coloring of the projected row and column pairs. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- Proper colorings of the row pairs and the column pairs combine into
a product coloring. Keeping a largest class provides an interval cover. -/
theorem exists_halfSixInterval_cover_of_row_column_coloring
    {n p : ℕ} {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (paths : Fin p → List (Fin n)) (rowColor : Fin p × Fin n → A)
    (columnColor : Fin p × Fin n → B)
    (rows : ∀ pair ∈ halfSixRowColumnPairs paths, ∀ x ∈ pair, ∀ y ∈ pair,
      x ≠ y → x.1 = y.1 → rowColor x ≠ rowColor y)
    (columns : ∀ pair ∈ halfSixRowColumnPairs paths, ∀ x ∈ pair, ∀ y ∈ pair,
      x ≠ y → x.2 = y.2 → columnColor x ≠ columnColor y) :
    let cells := pieceIncidences paths univ
    ∃ deleted ⊆ cells, HalfSixIntervalTriangleIncidenceCover paths deleted ∧
      cells.card ≤ (Fintype.card A * Fintype.card B) * (cells.card - deleted.card) := by
  classical
  let cells := pieceIncidences paths univ
  let color (cell : Fin p × Fin n) := (rowColor cell, columnColor cell)
  let fiber (tag : A × B) := cells.filter fun cell => color cell = tag
  obtain ⟨tag, _, maximum⟩ := exists_max_image (univ : Finset (A × B))
    (fun tag => (fiber tag).card) Finset.univ_nonempty
  let keep := fiber tag
  let deleted := cells \ keep
  have keepSub : keep ⊆ cells := filter_subset _ _
  have total : cells.card = ∑ t : A × B, (fiber t).card :=
    card_eq_sum_card_fiberwise (f := color) (t := univ) (fun _ _ => mem_univ _)
  have mass : cells.card ≤ (Fintype.card A * Fintype.card B) * keep.card := by
    rw [total]
    calc
      _ ≤ ∑ _ : A × B, keep.card := sum_le_sum (fun t _ => maximum t (mem_univ _))
      _ = _ := by simp
  refine ⟨deleted, sdiff_subset, halfSixIntervalTriangleIncidenceCover_of_hits_row_column_pairs
    paths deleted ?_, ?_⟩
  · intro pair member
    have position := halfSixRowColumnPairs_card_and_position member
    obtain ⟨x, y, apart, rfl⟩ := card_eq_two.mp position.1
    have xPair : x ∈ ({x,y} : Finset _) := by simp
    have yPair : y ∈ ({x,y} : Finset _) := by simp
    have support := halfSixRowColumnPairs_supported member
    have colorApart : color x ≠ color y := by
      intro eq
      rcases position.2 x xPair y yPair with row | column
      · exact rows _ member x xPair y yPair apart row (congrArg Prod.fst eq)
      · exact columns _ member x xPair y yPair apart column (congrArg Prod.snd eq)
    by_cases xKeeps : x ∈ keep
    · have yErased : y ∉ keep := fun on =>
        colorApart ((mem_filter.mp xKeeps).2.trans (mem_filter.mp on).2.symm)
      exact ⟨y, mem_inter.mpr ⟨yPair, mem_sdiff.mpr ⟨support yPair, yErased⟩⟩⟩
    · exact ⟨x, mem_inter.mpr ⟨xPair, mem_sdiff.mpr ⟨support xPair, xKeeps⟩⟩⟩
  · have split : deleted.card + keep.card = cells.card := by
      change (cells \ keep).card + keep.card = cells.card
      rw [card_sdiff_of_subset keepSub, Nat.sub_add_cancel (card_le_card keepSub)]
    have exactMass : cells.card - deleted.card = keep.card := by omega
    rw [exactMass]
    exact mass

/-- Opposite pruning followed by product coloring yields an indexed
output-average half-six witness. The retention factor is (784) times the
two color counts multiplied together. -/
theorem regularization_list_output_average_half_six_of_row_column_coloring
    {n p : ℕ} {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (rowColor : Fin p × Fin n → A) (columnColor : Fin p × Fin n → B)
    (rows : ∀ pair ∈ halfSixRowColumnPairs (removeOppositeIntersections paths),
      ∀ x ∈ pair, ∀ y ∈ pair, x ≠ y → x.1 = y.1 → rowColor x ≠ rowColor y)
    (columns : ∀ pair ∈ halfSixRowColumnPairs (removeOppositeIntersections paths),
      ∀ x ∈ pair, ∀ y ∈ pair, x ≠ y → x.2 = y.2 → columnColor x ≠ columnColor y) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ (784 * (Fintype.card A * Fintype.card B)) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let pruned := removeOppositeIntersections paths
  let C := Fintype.card A * Fintype.card B
  let M := ∑ i, (paths i).length
  let K := ∑ i, (pruned i).length
  have simplePruned (i : Fin p) : (pruned i).Nodup :=
    (removeOppositeIntersections_sublist paths i).nodup (simple i)
  obtain ⟨deleted, occupied, cover, mass⟩ :=
    exists_halfSixInterval_cover_of_row_column_coloring pruned rowColor columnColor rows columns
  change (pieceIncidences pruned univ).card ≤ C * ((pieceIncidences pruned univ).card - deleted.card) at mass
  rw [pieceIncidences_card simplePruned] at mass
  change K ≤ C * (K - deleted.card) at mass
  have fit : deleted.card ≤ K :=
    (card_le_card occupied).trans_eq (pieceIncidences_card simplePruned univ)
  have retained : M ≤ 2 * K := removeOppositeIntersections_mass simple free (by decide)
  have paid : M + (2 * C) * deleted.card ≤ (2 * C) * K := by
    have bound := retained.trans (Nat.mul_le_mul_left 2 mass)
    calc
      _ ≤ 2 * (C * (K - deleted.card)) + (2 * C) * deleted.card :=
        Nat.add_le_add_right bound _
      _ = (2 * C) * ((K - deleted.card) + deleted.card) := by ring
      _ = _ := by rw [Nat.sub_add_cancel fit]
  have cleaner := regularization_list_output_average_half_six_of_interval_triangle_cover
    (r := 2 * C) paths simple free hn hp dense long deleted cover (by
      dsimp only
      rw [inter_eq_right.mpr occupied]
      exact paid)
  rw [show 392 * (2 * C) = 784 * C by ring] at cleaner
  exact cleaner

/-- The product coloring also keeps the distinct nonempty output form. -/
theorem regularization_literal_output_average_half_six_of_row_column_coloring
    {n p : ℕ} {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (rowColor : Fin p × Fin n → A) (columnColor : Fin p × Fin n → B)
    (rows : ∀ pair ∈ halfSixRowColumnPairs (removeOppositeIntersections paths),
      ∀ x ∈ pair, ∀ y ∈ pair, x ≠ y → x.1 = y.1 → rowColor x ≠ rowColor y)
    (columns : ∀ pair ∈ halfSixRowColumnPairs (removeOppositeIntersections paths),
      ∀ x ∈ pair, ∀ y ∈ pair, x ≠ y → x.2 = y.2 → columnColor x ≠ columnColor y) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧
      M ≤ (14112 * (Fintype.card A * Fintype.card B)) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let C := Fintype.card A * Fintype.card B
  obtain ⟨v, vFit, q, qFit, clean, distinctClean, nonempty, simple, allowed, retained, upper, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention
      (half := true) (retention := 784 * C) paths distinct (fun i => (valid i).1)
      (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_of_row_column_coloring
        paths (fun i => (valid i).2) free hn hp dense long rowColor columnColor rows columns)
  rw [show 18 * (784 * C) = 14112 * C by ring] at retained
  exact ⟨v, vFit, q, qFit, clean, distinctClean, fun i => ⟨nonempty i, simple i⟩,
    allowed, retained, upper, caps⟩

end OnlineReachabilityPreservers
