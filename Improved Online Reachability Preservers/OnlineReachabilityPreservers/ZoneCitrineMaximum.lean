import OnlineReachabilityPreservers.ZoneCitrineFull

/-! A single path-count range for full inputs at every cutoff from seven on, including both maximum conventions. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Citrine
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open WideBudget (Clean DistinctClean)
variable {k : ℕ}

theorem indexed (large : 7 ≤ k) (room : Region n p) (hn : 0 < n) (hp : 0 < p)
    (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (ok : localOrderAdmissible false k rows) (long : p ≤ ∑ i, (rows i).length) :
    Clean false n p k (∑ i, (rows i).length) := by
  have bound := (tall hn room).trans long
  rcases overlap (M := ∑ i, (rows i).length) room with fit|high
  · have free : BridgeFree (Before rows) k := ok
    exact WideBudget.of_box rows ss free.halfFree (by omega) hn hp (by omega) long fit
  exact clean ss large ok hn hp bound long high

theorem literal (large : 7 ≤ k) (room : Region n p) (hn : 0 < n) (hp : 0 < p)
    (rows : Fin p → List (Fin n)) (different : Function.Injective rows)
    (path : ∀ i, rows i ≠ [] ∧ (rows i).Nodup) (ok : localOrderAdmissible false k rows) :
    DistinctClean false n p k (∑ i, (rows i).length) := by
  have long : p ≤ ∑ i, (rows i).length := calc
    p = ∑ _i : Fin p, 1 := by simp
    _ ≤ _ := sum_le_sum fun i _ => List.length_pos_iff.mpr (path i).1
  exact regularization_list_frozen_distinct_of_indexed (retention := 294)
    rows different (fun i => (path i).1) (fun i => (path i).2) ok (by omega) hn hp
    (by have := tall hn room; omega) (by decide) (indexed large room hn hp rows (fun i => (path i).2) ok)

theorem indexed_maximum (large : 7 ≤ k) (room : Region n p) (hn : 0 < n) (hp : 0 < p) :
    ∃ rows : Fin p → List (Fin n), (∀ i, (rows i).Nodup) ∧ localOrderAdmissible false k rows ∧
      (∀ other : Fin p → List (Fin n), (∀ i, (other i).Nodup) → localOrderAdmissible false k other →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      Clean false n p k (∑ i, (rows i).length) := by
  obtain ⟨rows,ss,ok,top,_,long⟩ := localOrderExtremal_isDense n p k false hn hp
  exact ⟨rows,ss,ok,top,indexed large room hn hp rows ss ok long⟩

/-- For the distinct full maximum, feasibility is required. No half-to-full comparison is assumed. -/
theorem literal_maximum (large : 7 ≤ k) (room : Region n p) (hn : 0 < n) (hp : 0 < p)
    (feasible : ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ localOrderAdmissible false k rows) :
    ∃ rows : Fin p → List (Fin n), Function.Injective rows ∧
      (∀ i, rows i ≠ [] ∧ (rows i).Nodup) ∧ localOrderAdmissible false k rows ∧
      (∀ other : Fin p → List (Fin n), Function.Injective other →
        (∀ i, other i ≠ [] ∧ (other i).Nodup) → localOrderAdmissible false k other →
        (∑ i, (other i).length) ≤ ∑ i, (rows i).length) ∧
      DistinctClean false n p k (∑ i, (rows i).length) := by
  obtain ⟨rows,d,v,ok,top,_⟩ := localOrderDistinctExtremal_isDense false hp feasible
  exact ⟨rows,d,v,ok,top,literal large room hn hp rows d v ok⟩

end OnlineReachabilityPreservers.Detour.Citrine
