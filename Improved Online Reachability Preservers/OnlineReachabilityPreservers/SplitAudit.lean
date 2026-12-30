import OnlineReachabilityPreservers.Bridges
import Mathlib.Data.Fin.VecNotation
namespace OnlineReachabilityPreservers.SourceAudit

open Finset

def BeforeIn {I V : Type*} [DecidableEq V] (paths : I → List V) (i : I) (u v : V) : Prop :=
  u ∈ paths i ∧ v ∈ paths i ∧ (paths i).idxOf u < (paths i).idxOf v

private def pathIndices {I V : Type*} {k : ℕ} {before : I → V → V → Prop} (b : Bridge before k) :
    Fin (k + 2) → I := Fin.cases b.river b.arc

private theorem pathIndices_injective {I V : Type*} {k : ℕ} {before : I → V → V → Prop} (b : Bridge before k) :
    Function.Injective (pathIndices b) := by
  intro i j h
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · rfl
  · exact (b.river_ne_arc j h).elim
  · exact (b.river_ne_arc i h.symm).elim
  · exact congrArg Fin.succ (b.distinctArcs h)

/-- A bridge of size `k + 2` requires that many distinct paths. -/
theorem bridge_path_count_le {I V : Type*} [Fintype I] {k : ℕ} {before : I → V → V → Prop}
    (b : Bridge before k) : k + 2 ≤ Fintype.card I := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (pathIndices b) (pathIndices_injective b)

end OnlineReachabilityPreservers.SourceAudit
