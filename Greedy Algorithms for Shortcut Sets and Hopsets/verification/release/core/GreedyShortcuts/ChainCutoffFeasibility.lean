import GreedyShortcuts.ChainNewSaturation
import GreedyShortcuts.FiniteThresholdGreedy

/-! The endpoint floors characterize the cutoffs attainable by the original
important-pair objective and the associated raw-sum greedy rule. -/
namespace GreedyShortcuts.ChainDistance.Context

open Finset SimpleGraph DirectedPaths ChainFirst
open LinearDistancePreservers.ConsistentTiebreaking

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem important_entry_of_reachable {s v : V} {c : I} (hr : Reachable T.G s v)
    (hc : label T.chains v = some c) :
    (s,entry T.chains s c) ∈ T.important ∧ label T.chains (entry T.chains s c) = some c := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (mem_of_label T.chains hc)
  have hm : (reachableIndices T.chains s c).Nonempty :=
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi ▸ hr⟩⟩
  exact ⟨Finset.mem_image.mpr ⟨(s,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩,rfl⟩,
    (T.entry_spec hm).2⟩

theorem diagonal_distance_eq_floor (H : Finset (V × V)) (s : V) :
    T.distance H s s = T.endpointFloor s s := by
  have hr := reachable_refl T.G s
  apply le_antisymm _ (T.endpointFloor_le_distance H hr)
  simpa [count,chainSet,endpointFloor] using T.distance_le_walk H hr .nil (allowed_nil _ _)

/-- At an attainable cutoff every active state admits a strict raw gain. -/
theorem progress_of_endpoint_floors (D : ℕ)
    (hf : ∀ st ∈ T.important, T.endpointFloor st.1 st.2 ≤ D)
    (H : Finset (V × V)) (hbad : ¬ T.stopped D H) :
    ∃ e ∈ candidates T.G, T.potential (insert e H) < T.potential H := by
  classical
  simp only [stopped, not_forall, not_le] at hbad
  obtain ⟨⟨s,t⟩,hst,hfar⟩ := hbad
  change D < T.distance H s t at hfar
  have hfloor : T.endpointFloor s t ≤ D := hf (s,t) hst
  have hne : s ≠ t := by
    intro he
    subst t
    exact (Nat.not_lt_of_ge ((T.diagonal_distance_eq_floor H s).trans_le hfloor)) hfar
  have he := (mem_candidates T.G (s,t)).mpr ⟨hne,(T.important_spec hst).1⟩
  have hs := T.direct_important_candidate_saturated H he hst
  refine ⟨(s,t),he,?_⟩
  apply Finset.sum_lt_sum
  · intro st _
    exact T.distance_antitone st.1 st.2 (Finset.subset_insert _ _)
  · exact ⟨(s,t),hst,(hs.trans_le hfloor).trans_lt hfar⟩

/-- The original potential and stopping test also define a finite greedy
system when a cutoff below two is attainable. -/
noncomputable def feasibleCutoffAlgorithm (D : ℕ)
    (hf : ∀ st ∈ T.important, T.endpointFloor st.1 st.2 ≤ D) :
    FiniteThresholdGreedy.System (V × V) where
  candidates := candidates T.G
  potential := T.potential
  stopped := T.stopped D
  stopped_mono := T.stopped_mono D
  progress := fun H _ => T.progress_of_endpoint_floors D hf H

theorem exists_legal_stopped_iff_floor (D : ℕ) :
    (∃ H ⊆ candidates T.G, T.stopped D H) ↔
      ∀ st ∈ T.important, T.endpointFloor st.1 st.2 ≤ D := by
  constructor
  · rintro ⟨H,_,hH⟩ st hi
    exact (T.endpointFloor_le_distance H (T.important_spec hi).1).trans (hH st hi)
  · intro hf
    let A := T.feasibleCutoffAlgorithm D hf
    exact ⟨(A.run A.candidates.card).1,(A.run A.candidates.card).2,A.run_terminates⟩

theorem no_cutoff_one_of_cross_chain {s v : V} {c d : I} (hr : Reachable T.G s v)
    (hs : label T.chains s = some c) (hv : label T.chains v = some d) (hne : c ≠ d) :
    ∀ H, ¬ T.stopped 1 H := by
  obtain ⟨hi,ht⟩ := T.important_entry_of_reachable hr hv
  intro H hstop
  have hb := T.endpointFloor_le_distance H (T.important_spec hi).1
  rw [T.endpointFloor_eq_two hs ht hne] at hb
  have hu := hstop _ hi
  change T.distance H s (entry T.chains s d) ≤ 1 at hu
  omega

end GreedyShortcuts.ChainDistance.Context
