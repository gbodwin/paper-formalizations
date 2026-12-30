import OnlineReachabilityPreservers.SplitClosedGraph
import OnlineReachabilityPreservers.SplitClosedFrozen
import OnlineReachabilityPreservers.OfflineBridgeConverse

/-! Bridge benchmarks on the original graph and demand counts. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.SplitClosed
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M : ℕ} {half : Bool} {bound : ℕ → Prop}

theorem ordered_mass {W : Type} [LinearOrder W]
    (top : Maximum false half bound n p M) (vertices : W ≃ Fin n)
    (paths : Fin p → Finset W) (present : ∀ i, (paths i).Nonempty)
    (legal : ∀ k, bound k → Free half k (PathBefore paths)) :
    (∑ i, (paths i).card) ≤ M := by
  let rows (i : Fin p) := ((paths i).sort).map vertices
  have restored (j : Fin p) : (rows j).map vertices.symm = (paths j).sort := by
    simp [rows,List.map_map,Function.comp_def]
  have split : Split (PathBefore paths) (Before rows) := by
    refine ⟨id,vertices.symm,monotone_id,?_,fun _ _ a b => ⟨a,vertices.symm.injective b⟩⟩
    intro i x y step
    have simple : ((rows i).map vertices.symm).Nodup := by rw [restored]; exact sort_nodup _ _
    have mapped := listBefore_map vertices.symm simple step
    exact listBefore_of_sorted_finset (by simpa only [restored,id_eq] using mapped)
  have fam : Family false half bound rows := by
    refine ⟨by simp,?_,fun k hk => Free.split (legal k hk) split⟩
    intro i
    exact ⟨List.length_pos_iff.mp (by simpa [rows] using card_pos.mpr (present i)),
      (sort_nodup _ _).map vertices.injective⟩
  simpa only [mass,rows,List.length_map,length_sort] using top.2 rows fam

variable {V : Type} [LinearOrder V] [Fintype V]

private theorem marked_present (G : Arcs V) (paths : Fin p → Finset V)
    (nonempty : ∀ i, (paths i).Nonempty) (i : Fin p) :
    (topologicalPaths G paths i).Nonempty :=
  (nonempty i).map

/-- Appendix A, on the actual online output at every prefix. -/
theorem online_upper (G : Arcs V) (D : List (V × V))
    (top : Maximum false true bound (Fintype.card V) D.length M) :
    let H := sinkPreserver G D
    H ⊆ G ∧ Preserves G H D ∧ H.card+D.length ≤ M+2*Fintype.card V := by
  let C := condensation G
  let P := D.map (projectDemand G)
  have size : P.length = D.length := List.length_map _
  have topP : Maximum false true bound (Fintype.card V) P.length M := by rwa [size]
  have cap := ordered_mass topP ((topologicalEquiv C).symm.trans (Fintype.equivFin V))
    (topologicalPaths C (compressed C P))
    (marked_present C _ (fun i => ⟨(P.get i).2,mem_insert_self _ _⟩))
    (fun k _ => ordered_forward (condensation_dag G) P k)
  simp only [topologicalPaths,card_map] at cap
  have dag : IsDAG C := condensation_dag G
  rw [compressed_total dag P,size] at cap
  obtain ⟨sub,ok,cost⟩ := sinkPreserver_spec G D
  change (sinkPreserver G D).card ≤ (forwardRun C P).card + _ at cost
  exact ⟨sub,ok,by omega⟩

/-- Lemma 14 with the internal split-closed benchmark. -/
theorem offline_upper (G : Arcs V) (D : List (V × V)) (hp : 0 < D.length)
    (top : Maximum false false bound (Fintype.card V) D.length M) :
    let H := offlinePreserver G D
    H ⊆ G ∧ Preserves G H D ∧ H.card+D.length ≤ M+2*Fintype.card V ∧ H.card ≤ 3*M := by
  let C := condensation G
  let P := D.map (projectDemand G)
  let J := offlinePrune C P
  have size : P.length = D.length := List.length_map _
  have topP : Maximum false false bound (Fintype.card V) P.length M := by rwa [size]
  obtain ⟨_,_,count,free⟩ := offline (condensation_dag G) P
  have cap := ordered_mass topP ((topologicalEquiv J).symm.trans (Fintype.equivFin V))
    (topologicalPaths J (criticalCompressed J P))
    (marked_present J _ (fun i => ⟨(P.get i).2,mem_insert_self _ _⟩))
    (fun k _ => free k)
  rw [count] at cap
  change J.card + P.length ≤ M at cap
  obtain ⟨sub,correct,overhead⟩ := theorem9_lift offlinePrune G D
    (fun A _ T => (offlinePrune_spec A T).1) (fun A _ T => (offlinePrune_spec A T).2)
  have liftCap : (offlinePreserver G D).card ≤ J.card+2*Fintype.card V := overhead
  have dense := (top.dense hp).1
  exact ⟨sub,correct,by omega,by omega⟩

/-- The existing exact-budget hard DAG works for the revised β at infinity. -/
theorem offline_lower (hn : 2 ≤ n) (hp : p ≤ n^2)
    (top : Maximum false false (fun _ => True) n p M) :
    ∃ (G : Arcs (Fin n)) (D : Finset (Fin n × Fin n)), IsDAG G ∧ D.card = p ∧
      ∀ H ⊆ G, Preserves G H D.toList → M ≤ 24 * H.card := by
  obtain ⟨G,D,dag,count,forces⟩ := theorem14_offline_extremal_lower n p hn hp
  obtain ⟨paths,ok,rfl⟩ := top.1
  refine ⟨G,D,dag,count,fun H sub yes => forces H sub yes paths (fun i => (ok.2.1 i).2) ?_⟩
  intro d
  have free : BridgeFree (Before paths) (d+2) := Free.ordinary (ok.2.2 (d+2) trivial)
  exact free le_rfl

end OnlineReachabilityPreservers.SplitClosed
