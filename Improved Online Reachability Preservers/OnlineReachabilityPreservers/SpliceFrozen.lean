import OnlineReachabilityPreservers.SpliceRepair
import OnlineReachabilityPreservers.SpliceSplit
import OnlineReachabilityPreservers.FrozenBlockTrimming
import OnlineReachabilityPreservers.ComponentSplitCleaning

/-! At every half cutoff h+4 with h ≥ 2 the dense path split needs no structural assumptions.
The vertex split is a separate hypothesis. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Splice
open Finset
open Beacon (far)
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p M h : ℕ}

theorem regularization_list_frozen_half_fourth_power (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (hn : 0 < n) (hp : 0 < p)
    (dense : 100*n*(h+1) ≤ ∑ i, (rows i).length) (long : 100*p*h ≤ ∑ i, (rows i).length)
    (volume : 800 * (4*h)^4 * 200^3 * n^3 * p^2 ≤ (∑ i, (rows i).length)^4)
    (safe : HalfBridgeFree (Before (splitListVertices rows (4*(∑ i, (rows i).length)/n))) (h+4)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 12*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  intro M
  have tall := (Nat.le_mul_of_pos_right (100*n) (by omega : 0 < h+1)).trans dense
  have wide := (Nat.le_mul_of_pos_right (100*p) (by omega : 0 < h)).trans long
  let W := 4*M/n
  let copies := splitListVertices rows W
  apply regularization_list_frozen_after_quarter_width_deletions (half := true) (k := h+4)
    rows ss hn hp (by omega) (by omega)
  obtain ⟨pos,bound,_⟩ := four_average_width hn (show n ≤ M by omega)
  have raw := (regularization_list_counts rows ss (D := W) pos Nat.one_pos).1
  rw [Fintype.card_fin] at raw
  have room : Fintype.card (ListVertexBlockIndex rows W) ≤ 2*n := by
    change Fintype.card (ListVertexBlockIndex rows W) ≤ n + M/W at raw
    change 3*(M/W) ≤ n at bound
    omega
  have mass : (∑ i, (copies i).length) = M :=
    sum_congr rfl fun i _ => splitListVertices_length rows W i
  obtain ⟨kept,sub,ok,_,paid⟩ := repair copies (fun i => splitListVertices_simple rows W i (ss i))
    large safe hn hp room mass.le dense long volume
  rw [mass] at paid
  exact ⟨kept,sub,ok,show 3*M ≤ 4*(∑ i, (kept i).length) by omega⟩

theorem regularization_list_frozen_half_fourth_power_distinct (rows : Fin p → List (Fin n))
    (distinct : Function.Injective rows) (ne : ∀ i, rows i ≠ [])
    (ss : ∀ i, (rows i).Nodup) (large : 2 ≤ h) (free : HalfBridgeFree (Before rows) (h+4)) (hn : 0 < n) (hp : 0 < p)
    (dense : 100*n*(h+1) ≤ ∑ i, (rows i).length) (long : 100*p*h ≤ ∑ i, (rows i).length)
    (volume : 800 * (4*h)^4 * 200^3 * n^3 * p^2 ≤ (∑ i, (rows i).length)^4)
    (safe : HalfBridgeFree (Before (splitListVertices rows (4*(∑ i, (rows i).length)/n))) (h+4)) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) (h+4) ∧
      M ≤ 12*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  have tall := (Nat.le_mul_of_pos_right (100*n) (by omega : 0 < h+1)).trans dense
  exact regularization_list_frozen_distinct_of_indexed (half := true) (k := h+4)
    rows distinct ne ss free (by omega) hn hp (by omega) (by decide)
    (fun _ => regularization_list_frozen_half_fourth_power rows ss large hn hp dense long volume safe)

end OnlineReachabilityPreservers.Detour.Splice
