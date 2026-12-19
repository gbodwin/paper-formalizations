import OnlineReachabilityPreservers.FrozenDistinctCleaning
import OnlineReachabilityPreservers.OutputAverageDistinctCleaning

/-!
Cleaning for Appendices A and B of arXiv:2410.20471v1.

Both applications use cutoff four. Lemma 23 measures the maximum among
half-bridge-free systems, Lemma 39 among full-bridge-free systems. The
latter corrects the printed H to β. The two witnesses in each conclusion
distinguish the averages in the statement from the thresholds fixed in
the proof. They need not be the same family.
-/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.AppendixCleaning
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

/-- Number of vertex occurrences across the ordered paths. -/
def mass (paths : Fin p → List (Fin n)) : ℕ := ∑ i, (paths i).length

/-- Appendix A uses distinct nonempty simple paths and half exclusion through four. -/
def HalfFour (paths : Fin p → List (Fin n)) : Prop :=
  Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
    HalfBridgeFree (Before paths) 4

/-- Appendix B excludes all bridges through four on the same path model. -/
def FullFour (paths : Fin p → List (Fin n)) : Prop :=
  Function.Injective paths ∧ (∀ i, paths i ≠ [] ∧ (paths i).Nodup) ∧
    BridgeFree (Before paths) 4

/-- Lemma 23 at the cutoff used in Appendix A. H is the exact half maximum.
First use the output averages, then the starting averages H/n and H/p. -/
theorem lemma23 (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), HalfFour paths) :
    ∃ H : ℕ,
      (∃ paths : Fin p → List (Fin n), HalfFour paths ∧ mass paths = H) ∧
      (∀ paths : Fin p → List (Fin n), HalfFour paths → mass paths ≤ H) ∧
      (∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        HalfFour clean ∧ H ≤ 7056 * mass clean ∧ mass clean ≤ H ∧ listOutputAverageCaps clean) ∧
      (∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        HalfFour clean ∧ H ≤ 5000 * mass clean ∧ mass clean ≤ H ∧ frozenListCaps n p H clean) := by
  obtain ⟨paths, inj, rows, free, top, dense, _⟩ :=
    localOrderDistinctExtremal_isDense (k := 4) true hp feasible
  refine ⟨mass paths, ⟨paths, ⟨inj, rows, free⟩, rfl⟩,
    fun other h => top other h.1 h.2.1 h.2.2, ?_, ?_⟩
  · obtain ⟨v, hv, q, hq, clean, i, r, f, bounds⟩ :=
      regularization_list_output_average_four_distinct true paths inj rows free hn hp dense
    exact ⟨v, hv, q, hq, clean, ⟨i, r, f⟩, bounds⟩
  · obtain ⟨v, hv, q, hq, clean, i, ne, nd, f, bounds⟩ :=
      regularization_list_frozen_half_four_distinct paths inj (fun j => (rows j).1)
        (fun j => (rows j).2) free hn hp dense
    exact ⟨v, hv, q, hq, clean, ⟨i, fun j => ⟨ne j, nd j⟩, f⟩, bounds⟩

/-- Lemma 39 at the cutoff used in Appendix B. β is the exact full maximum.
Both witnesses use full exclusion. No comparison to H is required. -/
theorem lemma39 (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ paths : Fin p → List (Fin n), FullFour paths) :
    ∃ β : ℕ,
      (∃ paths : Fin p → List (Fin n), FullFour paths ∧ mass paths = β) ∧
      (∀ paths : Fin p → List (Fin n), FullFour paths → mass paths ≤ β) ∧
      (∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        FullFour clean ∧ β ≤ 7056 * mass clean ∧ mass clean ≤ β ∧ listOutputAverageCaps clean) ∧
      (∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
        FullFour clean ∧ β ≤ 119 * mass clean ∧ mass clean ≤ β ∧ frozenListCaps n p β clean) := by
  obtain ⟨paths, inj, rows, free, top, dense, _⟩ :=
    localOrderDistinctExtremal_isDense (k := 4) false hp feasible
  refine ⟨mass paths, ⟨paths, ⟨inj, rows, free⟩, rfl⟩,
    fun other h => top other h.1 h.2.1 h.2.2, ?_, ?_⟩
  · obtain ⟨v, hv, q, hq, clean, i, r, f, bounds⟩ :=
      regularization_list_output_average_four_distinct false paths inj rows free hn hp dense
    exact ⟨v, hv, q, hq, clean, ⟨i, r, f⟩, bounds⟩
  · obtain ⟨v, hv, q, hq, clean, i, ne, nd, f, bounds⟩ :=
      regularization_list_frozen_full_short_distinct (k := 4) (by decide) (by decide)
        paths inj (fun j => (rows j).1) (fun j => (rows j).2) free hn hp dense
    exact ⟨v, hv, q, hq, clean, ⟨i, fun j => ⟨ne j, nd j⟩, f⟩, bounds⟩

end OnlineReachabilityPreservers.AppendixCleaning
