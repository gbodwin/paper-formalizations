import OnlineReachabilityPreservers.DagReduction

/-! Preserve all demand parameters when lifting a DAG algorithm in Theorem 9. -/

namespace OnlineReachabilityPreservers

open Finset Relation

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Put each condensation edge between every pair of original vertices in its two components. -/
def dagWithOriginalLabels (G : Arcs V) : Arcs V :=
  (univ : Finset (V × V)).filter (fun e => projectDemand G e ∈ condensation G)

theorem edge_dagWithOriginalLabels {G : Arcs V} {u v : V} :
    Edge (dagWithOriginalLabels G) u v ↔
      Edge (condensation G) (componentLabel G u) (componentLabel G v) := by
  change (u,v) ∈ dagWithOriginalLabels G ↔ projectDemand G (u,v) ∈ condensation G
  constructor
  · intro member
    exact (Finset.mem_filter.mp member).2
  · intro member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,member⟩

private theorem projectSelectedReach {G H : Arcs V} {u v : V} (walk : Reach H u v) :
    Reach (H.image (projectDemand G)) (componentLabel G u) (componentLabel G v) := by
  induction walk with
  | refl => exact .refl
  | @tail x y _ edge ih =>
    exact ih.tail (mem_image.mpr ⟨(x,y),edge,rfl⟩)

private theorem projectSelected_subset {G H : Arcs V} (sub : H ⊆ dagWithOriginalLabels G) :
    H.image (projectDemand G) ⊆ condensation G := by
  intro edge member
  obtain ⟨⟨u,v⟩,inside,rfl⟩ := mem_image.mp member
  exact edge_dagWithOriginalLabels.mp (sub inside)

theorem dagWithOriginalLabels_dag (G : Arcs V) : IsDAG (dagWithOriginalLabels G) := by
  intro u v edge back
  exact condensation_dag G (edge_dagWithOriginalLabels.mp edge)
    (reach_mono (projectSelected_subset (subset_rfl : dagWithOriginalLabels G ⊆ _)) (projectSelectedReach back))

private theorem quotient_reach_on_original_labels {G : Arcs V} {a b : V} (walk : Reach (condensation G) a b) :
    ∀ u v, componentLabel G u = a → componentLabel G v = b → a ≠ b →
      Reach (dagWithOriginalLabels G) u v := by
  induction walk with
  | refl =>
    intro _ _ _ _ different
    exact (different rfl).elim
  | @tail x y _ edge ih =>
    intro u v hu hv _
    by_cases here : componentLabel G u = x
    · exact .single (edge_dagWithOriginalLabels.mpr (by rwa [here,hv]))
    · obtain ⟨_, original, _, _, label, _⟩ := edge_condensation.mp edge
      have fixed : componentLabel G x = x := label ▸ componentLabel_label G original
      have before := ih u x hu fixed (fun eq => here (hu.trans eq))
      exact before.tail (edge_dagWithOriginalLabels.mpr (by rwa [fixed,hv]))

/-- Run the DAG algorithm on the original demand list and keep fixed connectors inside each component. -/
def liftedOriginalLabelsRun (run : Arcs V → List (V × V) → Arcs V) (G : Arcs V)
    (D : List (V × V)) : Arcs V :=
  match D with
  | [] => ∅
  | _ :: _ => connectors G ∪ liftedArcs G ((run (dagWithOriginalLabels G) D).image (projectDemand G))

theorem liftedOriginalLabelsRun_prefix (run : Arcs V → List (V × V) → Arcs V)
    (online : ∀ G, IsDAG G → ∀ {P Q}, P.Nodup → Q.Nodup → P <+: Q → run G P ⊆ run G Q)
    (G : Arcs V) {D E : List (V × V)} (d : D.Nodup) (e : E.Nodup) (pref : D <+: E) :
    liftedOriginalLabelsRun run G D ⊆ liftedOriginalLabelsRun run G E := by
  cases D with
  | nil => exact empty_subset _
  | cons x xs =>
    cases E with
    | nil => simp at pref
    | cons y ys =>
      apply union_subset_union_right
      exact liftedArcs_mono G (image_subset_image (online _ (dagWithOriginalLabels_dag G) d e pref))

theorem theorem9_lift_original_labels (run : Arcs V → List (V × V) → Arcs V)
    (G : Arcs V) (D : List (V × V))
    (sub : run (dagWithOriginalLabels G) D ⊆ dagWithOriginalLabels G)
    (correct : Preserves (dagWithOriginalLabels G) (run (dagWithOriginalLabels G) D) D) :
    liftedOriginalLabelsRun run G D ⊆ G ∧ Preserves G (liftedOriginalLabelsRun run G D) D ∧
      (liftedOriginalLabelsRun run G D).card ≤ (run (dagWithOriginalLabels G) D).card + 2*Fintype.card V := by
  cases D with
  | nil => simp [liftedOriginalLabelsRun, Preserves]
  | cons d rest =>
    let H := run (dagWithOriginalLabels G) (d::rest)
    let H' := H.image (projectDemand G)
    let result := connectors G ∪ liftedArcs G H'
    change result ⊆ G ∧ Preserves G result (d::rest) ∧ result.card ≤ H.card + 2*Fintype.card V
    have inside : result ⊆ G := union_subset (connectors_subset G) (liftedArcs_subset G H')
    refine ⟨inside,?_,?_⟩
    · intro st member
      refine ⟨reach_mono inside, fun old => ?_⟩
      by_cases same : componentLabel G st.1 = componentLabel G st.2
      · exact reach_mono subset_union_left (connectors_reach same)
      · have aux := quotient_reach_on_original_labels (project_reach old) st.1 st.2 rfl rfl same
        have chosen : Reach H st.1 st.2 := (correct st member).mpr aux
        exact lift_selected_reach (projectSelected_subset sub) (projectSelectedReach chosen) st.1 st.2 rfl rfl
    · have conn := connectors_card G
      have cross := (liftedArcs_card G H').trans (card_image_le (s := H))
      have union := card_union_le (connectors G) (liftedArcs G H')
      change (connectors G ∪ liftedArcs G H').card ≤ _
      omega

/-- Theorem 9 for arbitrary pointwise bounds and either original endpoint count. -/
theorem theorem9_distinct_exact_bound (run : Arcs V → List (V × V) → Arcs V)
    (G : Arcs V) (D : List (V × V)) (endpoint : V × V → V) (f : ℕ → ℕ → ℕ → ℕ)
    (distinct : D.Nodup)
    (sub : ∀ K, IsDAG K → ∀ P, P.Nodup → run K P ⊆ K)
    (correct : ∀ K, IsDAG K → ∀ P, P.Nodup → Preserves K (run K P) P)
    (size : ∀ K, IsDAG K → ∀ P, P.Nodup →
      (run K P).card ≤ f (Fintype.card V) P.length (P.toFinset.image endpoint).card) :
    liftedOriginalLabelsRun run G D ⊆ G ∧ Preserves G (liftedOriginalLabelsRun run G D) D ∧
      (liftedOriginalLabelsRun run G D).card ≤ f (Fintype.card V) D.length (D.toFinset.image endpoint).card +
        2*Fintype.card V := by
  have dag := dagWithOriginalLabels_dag G
  obtain ⟨inside, pres, count⟩ := theorem9_lift_original_labels run G D
    (sub _ dag D distinct) (correct _ dag D distinct)
  exact ⟨inside, pres, count.trans (Nat.add_le_add_right (size _ dag D distinct) _)⟩

/-- Projection can lower the number of sources even when distinct demand pairs remain distinct. -/
theorem theorem9_projection_source_count_example :
    let G : Arcs (Fin 4) := {(0,1),(1,0),(0,2),(1,3)}
    let D : List (Fin 4 × Fin 4) := [(0,2),(1,3)]
    let projected := projectedDistinctDemands G D
    projected.length = D.length ∧ (projected.toFinset.image Prod.fst).card = 1 ∧
      (D.toFinset.image Prod.fst).card = 2 := by
  decide

end OnlineReachabilityPreservers
