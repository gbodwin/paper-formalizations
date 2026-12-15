import OnlineReachabilityPreservers.ShoalDisjoint
import OnlineReachabilityPreservers.ShoalClean

/-! A necessary packing with all three distinguished positions
disjoint across the entire collection. Auxiliary witnesses may overlap. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shoal
open Finset River
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

theorem separate_alternative (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    Result n p M ∨ ∀ thin : Fin p → List (Fin n), (∀ i, (thin i).Sublist (rows i)) →
      LinearMeet thin → NoDirectedComparisonTriangle thin →
      ∃ U, Separate thin (4*M/p) U ∧ 60*(∑ i, (thin i).length) < 59*M + 150*U.card := by
  intro M
  rcases many_alternative ss free hn hp dense long with done|bad
  · exact Or.inl done
  right
  intro thin sub meet safe
  obtain ⟨K,paths,high⟩ := bad thin sub meet safe
  obtain ⟨U,_,sep,le⟩ := reduce meet safe paths
  unfold M
  exact ⟨U,sep,by omega⟩
theorem separate_indexed (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) {thin : Fin p → List (Fin n)}
    (sub : ∀ i, (thin i).Sublist (rows i)) (meet : LinearMeet thin)
    (safe : NoDirectedComparisonTriangle thin)
    (low : let M := ∑ i, (rows i).length
      ∀ K, Separate thin (4*M/p) K → 59*M + 150*K.card ≤ 60*∑ i, (thin i).length) :
    Result n p (∑ i, (rows i).length) := by
  rcases separate_alternative ss free hn hp dense long with done|bad
  · exact done
  obtain ⟨K,pack,h⟩ := bad thin sub meet safe
  exact (h.not_ge (low K pack)).elim

theorem separate_literal (inj : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    {thin : Fin p → List (Fin n)}
    (sub : ∀ i, (thin i).Sublist (rows i)) (meet : LinearMeet thin)
    (safe : NoDirectedComparisonTriangle thin)
    (low : let M := ∑ i, (rows i).length
      ∀ K, Separate thin (4*M/p) K → 59*M + 150*K.card ≤ 60*∑ i, (thin i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v), Function.Injective out ∧
      (∀ i, out i ≠ []) ∧ (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧
      M ≤ 512*∑ i, (out i).length ∧ (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out :=
  regularization_list_frozen_distinct_of_indexed (half:=false) (retention:=512) rows inj ne
    ss free (by decide) hn hp dense (by decide) (fun long => separate_indexed ss free hn hp dense long sub meet safe low)

end OnlineReachabilityPreservers.Shoal
