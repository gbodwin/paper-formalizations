import Mathlib.Combinatorics.SimpleGraph.Star
import OnlineReachabilityPreservers.HalfFiveAcyclicRowOppositeCleaning
import OnlineReachabilityPreservers.HalfFivePartnerForestRepair
import OnlineReachabilityPreservers.RainbowListSearch

namespace OnlineReachabilityPreservers.SourceAudit

open Finset

/-- A search of prefixes avoiding the river and its earlier final arc
certifies half-bridge exclusion through the specified cutoff. -/
theorem halfFree_of_no_earlier_last_rainbow_prefix_through {V : Type*} [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V) (cutoff : ℕ)
    (checked : ∀ (fuel : Fin (min p (cutoff-1))) (river last : Fin p) (x z y : V), last < river →
      BeforeIn rows river x y → BeforeIn rows last z y →
      rainbowSearch rows fuel.val ((List.finRange p).filter (fun i => decide (i ≠ river ∧ i ≠ last)))
        x z = false) : HalfBridgeFree (BeforeIn rows) cutoff := by
  intro k allowedSize bridge earlier
  have cap := bridge_path_count_le bridge
  rw [Fintype.card_fin] at cap
  let a := bridge.arc (Fin.last k)
  let fuel : Fin (min p (cutoff-1)) := ⟨k,by omega⟩
  let allowed := (List.finRange p).filter (fun i => decide (i ≠ bridge.river ∧ i ≠ a))
  let v (i : Fin (k+1)) := bridge.vertex i.castSucc
  let arc (i : Fin k) := bridge.arc i.castSucc
  have present (i : Fin k) : arc i ∈ allowed := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _, decide_eq_true ?_⟩
    exact ⟨(bridge.river_ne_arc _).symm,fun eq => Fin.castSucc_ne_last i (bridge.distinctArcs eq)⟩
  have calls (i : Fin k) : BeforeIn rows (arc i) (v i.castSucc) (v i.succ) := by
    simpa only [arc,v,Fin.succ_castSucc] using bridge.arcStep i.castSucc
  have positive := rainbowSearch_of_chain rows v arc
    (bridge.distinctArcs.comp (Fin.castSucc_injective k)) allowed present calls
  have lastStep : BeforeIn rows a (v (Fin.last k)) (bridge.vertex (Fin.last (k+1))) := by
    simpa only [a,v,Fin.succ_last] using bridge.arcStep (Fin.last k)
  have negative := checked fuel bridge.river a _ _ _ earlier bridge.riverStep lastStep
  change rainbowSearch rows k allowed (v 0) (v (Fin.last k)) = false at negative
  rw [negative] at positive
  contradiction

/-- A search of prefixes avoiding the river and its earlier final arc
certifies half-bridge exclusion for every size. -/
theorem halfFree_of_no_earlier_last_rainbow_prefix {V : Type*} [DecidableEq V] {p : ℕ}
    (rows : Fin p → List V)
    (checked : ∀ (fuel river last : Fin p) (x z y : V), last < river →
      BeforeIn rows river x y → BeforeIn rows last z y →
      rainbowSearch rows fuel.val ((List.finRange p).filter (fun i => decide (i ≠ river ∧ i ≠ last)))
        x z = false) (cutoff : ℕ) : HalfBridgeFree (BeforeIn rows) cutoff :=
  halfFree_of_no_earlier_last_rainbow_prefix_through rows cutoff
    (fun fuel => checked ⟨fuel.val,fuel.isLt.trans_le (min_le_left _ _)⟩)

/-- Four rows with pairwise opposite comparisons through the same vertex. -/
def localOppositeCliqueRows : Fin 4 → List (Fin 7) :=
  ![[1,0,2,3],[4,0,1,5],[6,2,0,4],[3,5,0,6]]

local instance {I V : Type*} (rows : I → List V) [DecidableEq V] (i : I) (x y : V) :
    Decidable (BeforeIn rows i x y) := by unfold BeforeIn; infer_instance

local instance (i j : Fin 4) : Decidable (OppositeAtVertex localOppositeCliqueRows 0 i j) := by
  unfold OppositeAtVertex
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem localOppositeCliqueRows_certificate :
    ∀ (fuel river last : Fin 4) (x z y : Fin 7), last < river →
      BeforeIn localOppositeCliqueRows river x y → BeforeIn localOppositeCliqueRows last z y →
      rainbowSearch localOppositeCliqueRows fuel.val
        ((List.finRange 4).filter (fun i => decide (i ≠ river ∧ i ≠ last))) x z = false := by
  decide +kernel

theorem localOppositeCliqueRows_halfFree (cutoff : ℕ) :
    HalfBridgeFree (BeforeIn localOppositeCliqueRows) cutoff :=
  halfFree_of_no_earlier_last_rainbow_prefix localOppositeCliqueRows localOppositeCliqueRows_certificate cutoff

theorem localOppositeCliqueRows_clique :
    ∀ i j : Fin 4, OppositeAtVertex localOppositeCliqueRows 0 i j ↔ i ≠ j := by
  decide +kernel

/-- In this half-free family a local induced selection with at most one
opposite neighbor can keep only half of the rows incident with vertex zero. -/
theorem localOppositeCliqueRows_retained_card (retained : Finset (Fin 4))
    (safe : HasAtMostOneNeighbor (fun i j => OppositeAtVertex localOppositeCliqueRows 0 i j) retained) :
    retained.card ≤ 2 := by
  have bound : ∀ s : Finset (Fin 4), HasAtMostOneNeighbor (fun i j => i ≠ j) s → s.card ≤ 2 := by
    unfold HasAtMostOneNeighbor
    decide +kernel
  apply bound
  simpa only [HasAtMostOneNeighbor,localOppositeCliqueRows_clique] using safe

private theorem localOppositeCliqueRows_edge_endpoints :
    ∀ (i j : Fin 4) (x y : Fin 7),
      (BeforeIn localOppositeCliqueRows i x y ∧ BeforeIn localOppositeCliqueRows j y x ∨
        BeforeIn localOppositeCliqueRows j x y ∧ BeforeIn localOppositeCliqueRows i y x) →
      x ≠ y ∧ (x = 0 ∨ y = 0) := by
  decide +kernel

/-- The same family whose opposite graph at vertex zero is a four-clique
has an acyclic opposite graph on every row's own labels. -/
theorem localOppositeCliqueRows_acyclic_row_graph (i : Fin 4) :
    (rowOppositeGraph localOppositeCliqueRows i).IsAcyclic := by
  apply (SimpleGraph.isAcyclic_starGraph (0 : Fin 7)).anti
  intro x y edge
  obtain ⟨j,compares⟩ := edge
  exact SimpleGraph.starGraph_adj.mpr (localOppositeCliqueRows_edge_endpoints i j x y compares)

/-- The row-forest selection repairs the local four-clique example while
keeping at least eleven of the sixteen original incidences. -/
theorem localOppositeCliqueRows_forest_repair :
    ∃ kept : Fin 4 → List (Fin 7), (∀ i, (kept i).Sublist (localOppositeCliqueRows i)) ∧
      UniqueOppositePartnersAtVertices kept ∧ 11 ≤ ∑ i, (kept i).length := by
  obtain ⟨kept,sub,unique,mass⟩ := exists_local_opposite_partner_sublists_of_acyclic_row_graphs
    localOppositeCliqueRows (by decide) (localOppositeCliqueRows_halfFree 2)
    localOppositeCliqueRows_acyclic_row_graph
  have original : (∑ i, (localOppositeCliqueRows i).length) = 16 := by decide +kernel
  exact ⟨kept,sub,unique,by omega⟩

end OnlineReachabilityPreservers.SourceAudit
