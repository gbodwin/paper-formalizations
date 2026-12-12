import OnlineReachabilityPreservers.SeparatorComparison
import OnlineReachabilityPreservers.LocalOfflineBound
import OnlineReachabilityPreservers.OnlineSharp

/-! Compare the actual online construction with the indexed full
maximum at the same budgets. The graph and the demand list are arbitrary. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Comparison
open Finset
local notation "Before" => SourceAudit.BeforeIn
universe u
variable {V : Type u} [LinearOrder V] [Fintype V]

theorem pack_sorted {p : ℕ} (paths : Fin p → Finset V)
    (free : HalfBridgeFree (PathBefore paths) 4) :
    ∃ rows : Family (Fintype.card V) p, (∀ i, (rows i).Nodup) ∧
      HalfBridgeFree (Before rows) 4 ∧ mass rows = ∑ i, (paths i).card := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let rows (i : Fin p) := (paths i).sort.map e
  refine ⟨rows,fun i => (sort_nodup _ _).map e.injective,?_,by simp [mass,rows]⟩
  intro d size bridge earlier
  refine free size (bridge.mapVertices e.symm e.symm.injective ?_) earlier
  intro i a b step
  have eq (j : Fin p) : (rows j).map e.symm = (paths j).sort := by
    simp [rows,List.map_map,Function.comp_def]
  have mapped := listBefore_map e.symm ((eq i).symm ▸ sort_nodup _ _) step
  apply listBefore_of_sorted_finset
  simpa only [eq] using mapped

theorem pack_run {G : Arcs V} (dag : IsDAG G) (D : List (V × V)) :
    ∃ rows : Family (Fintype.card V) D.length, (∀ i, (rows i).Nodup) ∧
      HalfBridgeFree (Before rows) 4 ∧ mass rows = (forwardRun G D).card + D.length := by
  let paths := topologicalPaths G (compressed G D)
  let : Fintype (Set.range (reverseTopologicalKey G)) := Fintype.ofEquiv V (topologicalEquiv G)
  have pack := pack_sorted paths (orderedCompression_free dag D)
  have total : ∑ i, (paths i).card = (forwardRun G D).card + D.length := by
    simpa only [paths,topologicalPaths,card_map] using compressed_total dag D
  rw [total,← Fintype.card_congr (topologicalEquiv G)] at pack
  exact pack

/-- The SCC construction spends at most two connector arcs per vertex
beyond the mass of the compression, even retaining the demand count. -/
theorem online_account (G : Arcs V) (D : List (V × V)) :
    ∃ rows : Family (Fintype.card V) D.length, (∀ i, (rows i).Nodup) ∧
      HalfBridgeFree (Before rows) 4 ∧
      (sinkPreserver G D).card + D.length ≤ mass rows + 2*Fintype.card V := by
  have overhead := (sinkPreserver_spec G D).2.2
  have pack := pack_run (condensation_dag G) (D.map (projectDemand G))
  rw [List.length_map] at pack
  obtain ⟨rows,ss,ok,total⟩ := pack
  exact ⟨rows,ss,ok,by omega⟩

end OnlineReachabilityPreservers.Comparison
