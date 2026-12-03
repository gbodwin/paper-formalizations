import OnlineReachabilityPreservers.HalfSixIncidenceCore
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning

/-! Reduce the dense part of output-average half-six cleaning to rows
whose incidence support has no leaves. -/

namespace OnlineReachabilityPreservers

open Finset
local notation "Before" => SourceAudit.BeforeIn

/-- The indexed cleaning bound restricted to incidence cores of mass
greater than 390 times the larger ambient budget. -/
def DenseIncidenceCoreHalfSixOutputBound (n p K : ℕ) : Prop :=
  ∀ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) →
    HalfBridgeFree (Before rows) 6 → HasIncidenceNeighbors (pieceIncidences rows univ) →
    390 * max n p < ∑ i, (rows i).length →
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      (∑ i, (rows i).length) ≤ K * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ (∑ i, (rows i).length) ∧ listOutputAverageCaps clean

/-- A cleaner for half-six-free incidence cores suffices for arbitrary
simple half-six-free input, up to a constant change in retention. -/
theorem regularization_list_output_average_half_six_reduce_to_incidence_core {n p K : ℕ}
    (paths : Fin p → List (Fin n)) (simple : ∀ i, (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length) (long : p ≤ ∑ i, (paths i).length)
    (onCore : DenseIncidenceCoreHalfSixOutputBound n p K) :
    let M := ∑ i, (paths i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ max 392 ((196 * K + 194) / 195) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let M := ∑ i, (paths i).length
  by_cases low : M ≤ 392 * max n p
  · obtain ⟨v,vFit,q,qFit,clean,cleanSimple,allowed,mass,upper,caps⟩ :=
      regularization_list_output_average_of_linear_mass (k := 6) true hn hp dense long low
    exact ⟨v,vFit,q,qFit,clean,cleanSimple,allowed,
      mass.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),upper,caps⟩
  · obtain ⟨rows,sub,core,_,mass⟩ := exists_halfSixInterval_incidenceCore paths simple
    have rowSimple (i : Fin p) := (sub i).nodup (simple i)
    have rowFree : HalfBridgeFree (Before rows) 6 := by
      intro k size witness early
      let original := witness.mapVertices id Function.injective_id
        (fun i _ _ step => listBefore_of_sublist (simple i) (sub i) step)
      exact free size original early
    have budgets : n + p ≤ 2 * max n p := by
      have left : n ≤ max n p := le_max_left _ _
      have right : p ≤ max n p := le_max_right _ _
      omega
    have enough : 390 * max n p < ∑ i, (rows i).length := by omega
    have retains : 195 * M ≤ 196 * (∑ i, (rows i).length) := by omega
    have upper : (∑ i, (rows i).length) ≤ M :=
      Finset.sum_le_sum fun i _ => (sub i).length_le
    obtain ⟨v,vFit,q,qFit,clean,cleanSimple,allowed,lower,cleanUpper,caps⟩ :=
      onCore rows rowSimple rowFree core enough
    refine ⟨v,vFit,q,qFit,clean,cleanSimple,allowed,?_,cleanUpper.trans upper,caps⟩
    let factor := max 392 ((196 * K + 194) / 195)
    have round : 196 * K ≤ 195 * factor := by
      have ceil : 196 * K ≤ 195 * ((196 * K + 194) / 195) := by omega
      exact ceil.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 195)
    calc
      195 * M ≤ 196 * (∑ i, (rows i).length) := retains
      _ ≤ (196 * K) * (∑ i, (clean i).length) := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 196 lower
      _ ≤ 195 * (factor * (∑ i, (clean i).length)) := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ round

/-- The same dense indexed core bound yields distinct nonempty
output through the general distinct-row transfer. -/
theorem regularization_literal_output_average_half_six_reduce_to_incidence_core {n p K : ℕ}
    (paths : Fin p → List (Fin n)) (distinct : Function.Injective paths)
    (valid : ∀ i, paths i ≠ [] ∧ (paths i).Nodup)
    (free : HalfBridgeFree (Before paths) 6) (hn : 0 < n) (hp : 0 < p)
    (dense : n ≤ ∑ i, (paths i).length)
    (onCore : DenseIncidenceCoreHalfSixOutputBound n p K) :
    let M := ∑ i, (paths i).length
    let factor := max 392 ((196 * K + 194) / 195)
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ [] ∧ (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ M ≤ (18 * factor) * (∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  obtain ⟨v,vFit,q,qFit,clean,injective,nonempty,simple,allowed,lower,upper,caps⟩ :=
    regularization_list_output_average_distinct_of_indexed_with_retention (half := true)
      (retention := max 392 ((196 * K + 194) / 195))
      paths distinct (fun i => (valid i).1) (fun i => (valid i).2) free (by decide) hn hp dense
      (fun long => regularization_list_output_average_half_six_reduce_to_incidence_core
        paths (fun i => (valid i).2) free hn hp dense long onCore)
  exact ⟨v,vFit,q,qFit,clean,injective,fun i => ⟨nonempty i,simple i⟩,allowed,lower,upper,caps⟩

end OnlineReachabilityPreservers
