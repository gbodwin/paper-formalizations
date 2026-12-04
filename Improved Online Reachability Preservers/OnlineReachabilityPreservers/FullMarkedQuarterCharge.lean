import OnlineReachabilityPreservers.FullMarkedFrozen

/-! Account for actual row repair loss in full-bridge cleaning at the
output's own averages. -/

namespace OnlineReachabilityPreservers

open Finset

/-- The row component charge in a quarter rectangle, measured after
copying degrees at the widths fixed by the rectangle's original mass. -/
noncomputable def quarterCopiedRowCharge {a b : ℕ}
    (paths : Fin b → List (Fin a)) (k n p : ℕ) : ℕ :=
  let m := ∑ i, (paths i).length
  markedRowComponentOverflow (splitListVertices paths (2*m/n)) k (2*m/p)

/-- The same-index erasure after degree copying achieves the additive
loss bound using only the copied row component overflow. -/
theorem regularization_list_output_average_quarter_full_of_copied_row_charge {n p a b k : ℕ}
    (paths : Fin b → List (Fin a)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (vertices : a ≤ n/4) (indices : b ≤ p/4)
    (dense : 2*n ≤ ∑ i, (paths i).length) :
    let m := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      m ≤ 6*(∑ i, (clean i).length) + 4*quarterCopiedRowCharge paths k n p ∧
      (∑ i, (clean i).length) ≤ m ∧ listOutputAverageCaps clean := by
  let m := ∑ i, (paths i).length
  let D := 2*m/n
  let L := 2*m/p
  let copied := splitListVertices paths D
  obtain ⟨deleted, occupied, loss, room⟩ := exists_erase_marked_row_component_overflow copied k L
  let kept := erasePieceIncidences copied deleted
  have copiedMass : (∑ i, (copied i).length) = m :=
    sum_congr rfl (fun i _ => splitListVertices_length paths D i)
  have copiedSimple i : (copied i).Nodup := splitListVertices_simple paths D i (simple i)
  have exactLoss :=
    (erasePieceIncidences_mass_add_loss copiedSimple univ deleted).trans copiedMass
  rw [inter_eq_right.mpr occupied] at exactLoss
  have retained : m ≤ (∑ i, (kept i).length) + quarterCopiedRowCharge paths k n p :=
    exactLoss.symm.trans_le (Nat.add_le_add_left loss _)
  exact regularization_list_output_average_quarter_full_of_copied_row_repair
    paths simple allowed hn hp vertices indices dense
    ⟨kept, fun i => erasePieceIncidences_sublist copied deleted i, retained, room⟩

/-- A mass-retaining quarter rectangle whose copied row charge is
at most one eighth of its mass. The copied row labels use their original
order within the restricted family. -/
def HasSmallCopiedQuarterRowCharge {n p : ℕ} (paths : Fin p → List (Fin n)) (k M : ℕ) : Prop :=
  ∃ A : Finset (Fin n), A.card ≤ n/4 ∧ ∃ B : Finset (Fin p), B.card ≤ p/4 ∧
    let Q := relabelListPathsFin (restrictListPaths paths A B)
    let m := ∑ i, (Q i).length
    M ≤ 33*m ∧ 2*n ≤ m ∧ 8*quarterCopiedRowCharge Q k n p ≤ m

/-- On a quarter rectangle satisfying the charge test, keep at least
one twelfth of its mass and hence at least one 396th of the reference mass. -/
theorem regularization_list_output_average_full_of_small_copied_quarter_row_charge
    {n p k M : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (upper : (∑ i, (paths i).length) ≤ M)
    (charge : HasSmallCopiedQuarterRowCharge paths k M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ 396*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        listOutputAverageCaps clean := by
  obtain ⟨A, aFit, B, bFit, mass, dense, small⟩ := charge
  let quarter := restrictListPaths paths A B
  let Q := relabelListPathsFin quarter
  let m := ∑ i, (Q i).length
  have quarterSimple i : (quarter i).Nodup := restrictListPath_nodup (simple i.val) A
  have quarterAllowed := restrictListPaths_fullFree simple allowed A B
  obtain ⟨ordSimple, ordAllowed, ordMass, _, _⟩ :=
    relabelListPathsFin_spec (half := false) quarter quarterSimple quarterAllowed
  obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, retained, bound, caps⟩ :=
    regularization_list_output_average_quarter_full_of_copied_row_charge Q ordSimple ordAllowed hn hp
      (by simpa only [Fintype.card_coe] using aFit) (by simpa only [Fintype.card_coe] using bFit) dense
  have mUpper : m ≤ M := ordMass.trans_le
    ((restrictListPaths_total_length_le paths simple A B).trans upper)
  change M ≤ 33*m at mass
  change 8*quarterCopiedRowCharge Q k n p ≤ m at small
  change m ≤ 6*(∑ i, (clean i).length) + 4*quarterCopiedRowCharge Q k n p at retained
  exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, by omega, bound.trans mUpper, caps⟩

/-- Exact quarter selection supplies the mass test in the dense
regime, so only the charge of the resulting rectangles needs a bound. -/
theorem hasSmallCopiedQuarterRowCharge_of_exact_quarter_charge {n p k M : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (retained : M ≤ 2*(∑ i, (paths i).length)) (high : 392*max n p < M)
    (charge : ∀ (A : Finset (Fin n)) (B : Finset (Fin p)), A.card ≤ n/4 → B.card ≤ p/4 →
      let Q := relabelListPathsFin (restrictListPaths paths A B)
      let m := ∑ i, (Q i).length
      M ≤ 33*m → 8*quarterCopiedRowCharge Q k n p ≤ m) :
    HasSmallCopiedQuarterRowCharge paths k M := by
  obtain ⟨A, B, aFit, bFit, _, lower⟩ := restrictListPaths_quarter_exact_dense paths simple retained high
  have ord := relabelListPathsFin_mass (restrictListPaths paths A B)
  have mass := lower
  rw [← ord] at mass
  refine ⟨A, aFit, B, bFit, mass, ?_, charge A B aFit bFit mass⟩
  have le := le_max_left n p
  omega

/-- At low reference mass use the elementary witness, and in the
dense regime use a fitting rectangle with small copied-row charge. -/
theorem regularization_list_output_average_full_of_copied_quarter_row_charge
    {n p k M : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (paths i).length) ≤ M)
    (charge : 392*max n p < M → HasSmallCopiedQuarterRowCharge paths k M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ 396*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        listOutputAverageCaps clean := by
  by_cases low : M ≤ 392*max n p
  · obtain ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, keep, bound, caps⟩ :=
      regularization_list_output_average_of_linear_mass false hn hp dense long low
    exact ⟨v, vFit, q, qFit, clean, cleanSimple, cleanFree, by omega, bound, caps⟩
  exact regularization_list_output_average_full_of_small_copied_quarter_row_charge
    paths simple allowed hn hp upper (charge (Nat.lt_of_not_ge low))

/-- The copied-row charge gives the same caps with distinct nonempty
paths, using the literal transfer at cutoffs of at least two. -/
theorem regularization_literal_output_average_full_of_copied_quarter_row_charge
    {n p k : ℕ} (paths kept : Fin p → List (Fin n))
    (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (sub : ∀ i, (kept i).Sublist (paths i))
    (charge : let M := ∑ i, (paths i).length
      392*max n p < M → HasSmallCopiedQuarterRowCharge kept k M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      localOrderAdmissible false k clean ∧
      M ≤ 7128*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have keptSimple i := (sub i).nodup (valid i).2
  have keptAllowed := localOrderAdmissible_of_sublist (fun i => (valid i).2) sub allowed
  have upper : (∑ i, (kept i).length) ≤ ∑ i, (paths i).length :=
    sum_le_sum fun i _ => (sub i).length_le
  obtain ⟨v, vFit, q, qFit, clean, injective, nonempty, simple, free, keep, bound, caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (retention := 396)
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) allowed two hn hp dense
      (fun long => regularization_list_output_average_full_of_copied_quarter_row_charge
        kept keptSimple keptAllowed hn hp dense long upper charge)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨nonempty i, simple i⟩, free, keep, bound, caps⟩

end OnlineReachabilityPreservers
