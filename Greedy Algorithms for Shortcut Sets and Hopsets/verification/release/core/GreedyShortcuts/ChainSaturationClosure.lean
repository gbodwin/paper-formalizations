import GreedyShortcuts.ChainNewSaturation
import GreedyShortcuts.ChainUncoveredRedundancy

/-! A state of the printed greedy rule can be represented by its saturated
choices, including choices with uncovered heads. This representation agrees
on all normalized distances under every common future augmentation. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph ChainFirst DirectedPaths
open LinearDistancePreservers.ConsistentTiebreaking
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- The static domain that contains every positive choice. -/
noncomputable def eligibleChoices : Finset (V × V) := by
  classical
  exact (candidates T.G).filter (fun e => e ∈ T.important ∨ label T.chains e.2 = none)

theorem eligibleChoices_legal : T.eligibleChoices ⊆ candidates T.G := fun _ he =>
  (Finset.mem_filter.mp he).1

theorem positive_choice_eligible {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {e : V × V} (he : e ∈ candidates T.G)
    (hpos : T.potential (insert e H) < T.potential H) : e ∈ T.eligibleChoices := by
  rcases e with ⟨u,v⟩
  apply Finset.mem_filter.mpr
  refine ⟨he,?_⟩
  by_cases hv : label T.chains v = none
  · exact Or.inr hv
  · exact Or.inl (Finset.mem_filter.mp (T.positive_covered_choice hH he hv hpos)).1

theorem eligible_choice_saturated_insertion (H : Finset (V × V)) {e : V × V}
    (he : e ∈ T.eligibleChoices) :
    T.distance (insert e H) e.1 e.2 = T.endpointFloor e.1 e.2 := by
  rcases e with ⟨u,v⟩
  obtain ⟨hc,hi | hv⟩ := Finset.mem_filter.mp he
  · exact T.direct_important_candidate_saturated H hc hi
  · obtain ⟨hne,hr⟩ := (mem_candidates T.G (u,v)).mp hc
    have h : (⊤ : SimpleGraph V).Adj u v := by simpa using hne
    let p : DWalk u v := .cons h .nil
    have hp : Allowed (T.graph (insert (u,v) H) u) p :=
      (allowed_cons _ h .nil).mpr ⟨⟨Or.inr (Finset.mem_union_right _ (Finset.mem_insert_self _ _)),
        Or.inr (Or.inl hv)⟩,allowed_nil _ _⟩
    apply Nat.le_antisymm _ (T.endpointFloor_le_distance _ hr)
    simpa [p,count,chainSet,endpointFloor] using T.distance_le_walk _ hr p hp

theorem eligible_choice_saturated_redundant {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {e : V × V} (he : e ∈ T.eligibleChoices)
    (hsat : T.distance H e.1 e.2 = T.endpointFloor e.1 e.2) (s t : V) :
    T.distance (insert e H) s t = T.distance H s t := by
  rcases e with ⟨u,v⟩
  obtain ⟨hc,hi | hv⟩ := Finset.mem_filter.mp he
  · exact T.distance_insert_saturated_eq hH hi hsat s t
  · exact T.distance_insert_uncovered_saturated_eq hH ((mem_candidates T.G _).mp hc).2 hv hsat s t

/-- Keep the saturated choices in a fixed domain. The domain may be
smaller than `eligibleChoices` as long as it contains the state. -/
noncomputable def saturatedChoices (P H : Finset (V × V)) : Finset (V × V) := by
  classical
  exact P.filter (fun e => T.distance H e.1 e.2 = T.endpointFloor e.1 e.2)

theorem saturatedChoices_subset (P H : Finset (V × V)) : T.saturatedChoices P H ⊆ P :=
  fun _ he => (Finset.mem_filter.mp he).1

theorem subset_saturatedChoices {P H : Finset (V × V)} (hP : P ⊆ T.eligibleChoices)
    (hHP : H ⊆ P) : H ⊆ T.saturatedChoices P H := by
  intro e he
  apply Finset.mem_filter.mpr
  refine ⟨hHP he,?_⟩
  simpa only [Finset.insert_eq_of_mem he] using
    T.eligible_choice_saturated_insertion H (hP (hHP he))

theorem saturatedChoices_mono {P : Finset (V × V)} (hP : P ⊆ T.eligibleChoices) :
    Monotone (T.saturatedChoices P) := by
  intro H J hHJ e he
  obtain ⟨hp,hs⟩ := Finset.mem_filter.mp he
  have hr := (mem_candidates T.G _).mp (T.eligibleChoices_legal (hP hp)) |>.2
  exact Finset.mem_filter.mpr ⟨hp,T.saturated_mono hHJ hr hs⟩

private theorem union_saturated_choices_distance {H Q : Finset (V × V)}
    (hH : H ⊆ candidates T.G) (hQ : Q ⊆ T.eligibleChoices)
    (hsat : ∀ a ∈ Q, T.distance H a.1 a.2 = T.endpointFloor a.1 a.2) (s t : V) :
    T.distance (H ∪ Q) s t = T.distance H s t := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert a Q hnot ih =>
    have hQa : Q ⊆ T.eligibleChoices := (Finset.subset_insert _ _).trans hQ
    have ha := hQ (Finset.mem_insert_self _ _)
    have hr := (mem_candidates T.G _).mp (T.eligibleChoices_legal ha) |>.2
    have hs := T.saturated_mono (J := H ∪ Q) Finset.subset_union_left hr
      (hsat a (Finset.mem_insert_self _ _))
    rw [Finset.union_insert,T.eligible_choice_saturated_redundant
      (Finset.union_subset hH (hQa.trans T.eligibleChoices_legal)) ha hs,
      ih hQa (fun b hb => hsat b (Finset.mem_insert_of_mem hb))]

/-- Replacing the current augmentation by its saturation closure leaves
all normalized distances unchanged, even after any common legal insertion
batch. No shortest subpath is rebased as a minimum in this argument. -/
theorem saturation_representation {P H F : Finset (V × V)} (hP : P ⊆ T.eligibleChoices)
    (hHP : H ⊆ P) (hF : F ⊆ candidates T.G) (s t : V) :
    T.distance (T.saturatedChoices P H ∪ F) s t = T.distance (H ∪ F) s t := by
  classical
  let C := T.saturatedChoices P H
  have hC : C ⊆ T.eligibleChoices := (T.saturatedChoices_subset P H).trans hP
  have hH : H ⊆ C := T.subset_saturatedChoices hP hHP
  have hsat (e : V × V) (he : e ∈ C) :
      T.distance (H ∪ F) e.1 e.2 = T.endpointFloor e.1 e.2 :=
    (Finset.mem_filter.mp ((T.saturatedChoices_mono hP Finset.subset_union_left) he)).2
  have heq : (H ∪ F) ∪ C = C ∪ F := by
    ext e
    simp only [Finset.mem_union]
    constructor
    · rintro ((hh | hf) | hc)
      · exact Or.inl (hH hh)
      · exact Or.inr hf
      · exact Or.inl hc
    · tauto
  rw [← heq]
  exact T.union_saturated_choices_distance
    (Finset.union_subset (hH.trans (hC.trans T.eligibleChoices_legal)) hF) hC hsat s t

/-- The saturation closure is an exact state criterion on the chosen
domain. Equal closures give equal future scores and stopping predicates. -/
theorem saturation_eq_iff_all_future_distances {P H J : Finset (V × V)}
    (hP : P ⊆ T.eligibleChoices) (hHP : H ⊆ P) (hJP : J ⊆ P) :
    T.saturatedChoices P H = T.saturatedChoices P J ↔
      ∀ F ⊆ candidates T.G, ∀ s t, T.distance (H ∪ F) s t = T.distance (J ∪ F) s t := by
  constructor
  · intro heq F hF s t
    rw [← T.saturation_representation hP hHP hF s t, heq,
      T.saturation_representation hP hJP hF s t]
  · intro hf
    have hd : ∀ s t, T.distance H s t = T.distance J s t := fun s t => by
      simpa using hf ∅ (Finset.empty_subset _) s t
    ext e
    simp only [saturatedChoices,Finset.mem_filter,hd]

/-- Every edge of the selected original run is in the eligible domain. -/
theorem run_edges_eligible (D : ℕ) (hD : 2 ≤ D) (j : ℕ) :
    ((T.algorithm D hD).run j).1 ⊆ T.eligibleChoices := by
  let A := T.algorithm D hD
  induction j with
  | zero => simp [FiniteThresholdGreedy.System.run]
  | succ j ih =>
    rw [show (T.algorithm D hD).run (j+1) = A.step (A.run j) from A.run_succ j]
    by_cases hs : A.stopped (A.run j).1
    · rw [A.step_of_stopped (A.run j) hs]
      exact ih
    · have hstep : (A.step (A.run j)).1 = insert (A.bestEdge (A.run j) hs).1 (A.run j).1 := by
        simp only [FiniteThresholdGreedy.System.step,dite_eq_left hs]
      rw [hstep]
      exact Finset.insert_subset
        (T.positive_choice_eligible (A.run j).2 (A.bestEdge (A.run j) hs).2.1
          (A.bestEdge_improves (A.run j) hs)) ih

end GreedyShortcuts.ChainDistance.Context
