import OnlineReachabilityPreservers.FullMarkedCopiedRows
import OnlineReachabilityPreservers.FullMarkedQuarterCharge

/-! Full-bridge cleaning can choose the row order used by ordinary
degree copying. The mass bounds and budgets still refer to the original
family. -/

namespace OnlineReachabilityPreservers

open Finset

/-- Full bridges are preserved by an injective reindexing of the rows,
with no constraint on the order of the row indices. -/
theorem fullBridgeFree_of_row_reindex {I J V : Type*} [DecidableEq V]
    {paths : I → List V} {k : ℕ} (free : BridgeFree (SourceAudit.BeforeIn paths) k)
    (order : J ↪ I) :
    BridgeFree (SourceAudit.BeforeIn (paths ∘ order)) k := by
  intro d short
  exact ⟨fun b => (free short).false (b.mapPaths order order.injective (fun _ _ _ h => h))⟩

/-- A prescribed permutation can be used before copying the degrees of
a quarter rectangle. The additive loss is measured in that permutation. -/
theorem regularization_list_output_average_quarter_full_of_row_order {n p a b k : ℕ}
    (paths : Fin b → List (Fin a)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths) (order : Equiv.Perm (Fin b))
    (hn : 0 < n) (hp : 0 < p) (vertices : a ≤ n/4) (indices : b ≤ p/4)
    (dense : 2*n ≤ ∑ i, (paths i).length) :
    let m := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      m ≤ 6*(∑ i, (clean i).length) + 4*quarterCopiedRowCharge (paths ∘ order) k n p ∧
      (∑ i, (clean i).length) ≤ m ∧ listOutputAverageCaps clean := by
  have mass : (∑ i, ((paths ∘ order) i).length) = ∑ i, (paths i).length :=
    Equiv.sum_comp order (fun i => (paths i).length)
  simpa only [mass] using
    regularization_list_output_average_quarter_full_of_copied_row_charge (paths ∘ order)
      (fun i => simple (order i)) (fullBridgeFree_of_row_reindex allowed order.toEmbedding)
      hn hp vertices indices (mass.symm ▸ dense)

/-- The fixed original-average width and charge bound can use the
degree copies formed after any row permutation. -/
theorem regularization_list_frozen_full_of_copied_row_charge_in_order {n p k : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths) (order : Equiv.Perm (Fin p))
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (small : let M := ∑ i, (paths i).length
      18 * markedRowComponentOverflow (splitListVertices (paths ∘ order) (4*M/n)) k (4*M/p) ≤ M) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ 32*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧ frozenListCaps n p M clean := by
  have mass : (∑ i, ((paths ∘ order) i).length) = ∑ i, (paths i).length :=
    Equiv.sum_comp order (fun i => (paths i).length)
  have charged : let M := ∑ i, ((paths ∘ order) i).length
      18 * markedRowComponentOverflow (splitListVertices (paths ∘ order) (4*M/n)) k (4*M/p) ≤ M := by
    dsimp only
    rw [mass]
    exact small
  simpa only [mass] using
    regularization_list_frozen_full_of_small_copied_row_charge (paths ∘ order)
      (fun i => simple (order i)) (fullBridgeFree_of_row_reindex allowed order.toEmbedding)
      hn hp (mass.symm ▸ dense) (mass.symm ▸ long) charged

/-- In the dense branch one may choose an order in which there is a
quarter rectangle with small copied-row charge. -/
theorem regularization_list_output_average_full_of_copied_quarter_row_charge_in_order
    {n p k M : ℕ} (paths : Fin p → List (Fin n))
    (simple : ∀ i, (paths i).Nodup) (allowed : localOrderAdmissible false k paths)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (paths i).length) ≤ M)
    (charge : 392*max n p < M → ∃ order : Equiv.Perm (Fin p),
      HasSmallCopiedQuarterRowCharge (paths ∘ order) k M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ localOrderAdmissible false k clean ∧
      M ≤ 396*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
        listOutputAverageCaps clean := by
  by_cases low : M ≤ 392*max n p
  · exact regularization_list_output_average_full_of_copied_quarter_row_charge
      paths simple allowed hn hp dense long upper (fun high => (high.not_ge low).elim)
  obtain ⟨order, charged⟩ := charge (Nat.lt_of_not_ge low)
  have mass : (∑ i, ((paths ∘ order) i).length) = ∑ i, (paths i).length :=
    Equiv.sum_comp order (fun i => (paths i).length)
  exact regularization_list_output_average_full_of_small_copied_quarter_row_charge
    (paths ∘ order) (fun i => simple (order i)) (fullBridgeFree_of_row_reindex allowed order.toEmbedding)
    hn hp (mass.trans_le upper) charged

/-- Permuting the repaired rows before degree copying also works for
distinct nonempty full-mode inputs and outputs. -/
theorem regularization_literal_output_average_full_of_copied_quarter_row_charge_in_order
    {n p k : ℕ} (paths kept : Fin p → List (Fin n))
    (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (allowed : localOrderAdmissible false k paths) (two : 2 ≤ k)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (paths i).length)
    (sub : ∀ i, (kept i).Sublist (paths i))
    (charge : let M := ∑ i, (paths i).length
      392*max n p < M → ∃ order : Equiv.Perm (Fin p),
        HasSmallCopiedQuarterRowCharge (kept ∘ order) k M) :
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
      (fun long => regularization_list_output_average_full_of_copied_quarter_row_charge_in_order
        kept keptSimple keptAllowed hn hp dense long upper charge)
  exact ⟨v, vFit, q, qFit, clean, injective, fun i => ⟨nonempty i, simple i⟩, free, keep, bound, caps⟩

end OnlineReachabilityPreservers
