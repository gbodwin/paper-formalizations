import GreedyShortcuts.ChainLiveLateEntryDepth
import GreedyShortcuts.ChainLateEntryPhase
import GreedyShortcuts.ChainLateEntryOutput

/-! The new depth condition suffices for active halving and for the original
output-size bound. Saturation makes it enough to check depth at the initial
state of a phase or run. -/
namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths Finset
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

private theorem live_depth_phase_candidate {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (hst : (s,t) ∈ T.important) (L A : ℕ) (hL : 4 ≤ L)
    (hfar : L/2 < T.distance H s t) (hdepth : T.liveLateEntryDepth H s t ≤ A) :
    ∃ e ∈ candidates T.G, L^3 ≤ 131072*(A+1)^3*(T.potential H - T.potential (insert e H)) := by
  simpa only [← Nat.mul_assoc] using T.phase_cubic_of_candidate L (16384*(A+1)^3)
    (T.exists_cubic_drop_of_live_depth hH hst (L/2+1) A (by omega) (Nat.succ_le_iff.mpr hfar) hdepth)

theorem live_late_entry_phase_budget (H : ℕ → Finset (V × V)) (L A steps : ℕ)
    (hL : 4 ≤ L) (hstart : T.stopped L (H 0))
    (hlegal : ∀ i < steps, H i ⊆ candidates T.G)
    (hbest : ∀ i < steps, ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i)))
    (hactive : ∀ i < steps, ∃ st ∈ T.important,
      L/2 < T.distance (H i) st.1 st.2 ∧ T.liveLateEntryDepth (H i) st.1 st.2 ≤ A) :
    steps*L^2 ≤ 131072*(A+1)^3*T.important.card := by
  have h := T.phase_budget_of_candidate H L (131072*(A+1)^3) (L^3) steps hstart hbest (by
    intro i hi
    obtain ⟨⟨s,t⟩,hst,hfar,hdepth⟩ := hactive i hi
    exact T.live_depth_phase_candidate (hlegal i hi) hst L A hL hfar hdepth)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L by omega)
  simpa only [show steps*L^2*L = steps*L^3 by ring] using h

theorem run_live_late_entry_phase_stopped (D : ℕ) (hD : 2 ≤ D) (L A start : ℕ)
    (hcut : D ≤ L/2)
    (hdepth : let H := ((T.algorithm D hD).run start).1
      ∀ st ∈ T.important, L/2 < T.distance H st.1 st.2 → T.liveLateEntryDepth H st.1 st.2 ≤ A)
    (hstart : T.stopped L ((T.algorithm D hD).run start).1) :
    let rounds := 131072*(A+1)^3*T.important.card/L^2+1
    T.stopped (L/2) ((T.algorithm D hD).run (start+rounds)).1 := by
  have hL : 0 < L := by omega
  have h := T.run_half_phase_stopped_of_certificate D hD L start (131072*(A+1)^3) (L^3)
    hcut (pow_pos hL _) hstart (by
      intro H hH hsub hbad
      simp only [stopped, not_forall, not_le] at hbad
      obtain ⟨⟨s,t⟩,hst,hfar⟩ := hbad
      have hfirst := hfar.trans_le (T.distance_antitone s t hsub)
      have hA := (T.liveLateEntryDepth_antitone s t hsub).trans (hdepth (s,t) hst hfirst)
      exact T.live_depth_phase_candidate hH hst L A (by omega) hfar hA)
  dsimp only at h ⊢
  rwa [show L^3 = L^2*L by ring, Nat.mul_div_mul_right _ _ hL] at h

theorem live_depth_candidate_at_cutoff (D : ℕ) (hD : 2 ≤ D) (A : ℕ)
    (hdepth : ∀ p ∈ T.important, D < T.distance ∅ p.1 p.2 → T.liveLateEntryDepth ∅ p.1 p.2 ≤ A) :
    ∀ H ⊆ candidates T.G, ∀ p ∈ T.important, D < T.distance H p.1 p.2 →
      ∃ e ∈ candidates T.G, (T.distance H p.1 p.2)^3 ≤
        16384*(A+1)^3*(T.potential H - T.potential (insert e H)) := by
  intro H hH p hp hfar
  have hinit := hfar.trans_le (T.distance_antitone p.1 p.2 (empty_subset H))
  have hA := (T.liveLateEntryDepth_antitone p.1 p.2 (empty_subset H)).trans (hdepth p hp hinit)
  exact T.exists_cubic_drop_of_live_depth hH hp _ A (by omega) le_rfl hA

theorem stopped_after_live_late_entry_budget (D : ℕ) (hD : 2 ≤ D) (A : ℕ)
    (hdepth : ∀ p ∈ T.important, D < T.distance ∅ p.1 p.2 → T.liveLateEntryDepth ∅ p.1 p.2 ≤ A) :
    T.stopped D ((T.algorithm D hD).run (2*(16384*(A+1)^3*T.important.card/D^2+1))).1 :=
  T.stopped_after_original_cubic_budget D hD (16384*(A+1)^3) (by positivity)
    (T.live_depth_candidate_at_cutoff D hD A hdepth)

theorem trace_stopped_after_live_late_entry_budget (D : ℕ) (hD : 2 ≤ D) (A : ℕ)
    (hdepth : ∀ p ∈ T.important, D < T.distance ∅ p.1 p.2 → T.liveLateEntryDepth ∅ p.1 p.2 ≤ A)
    (H : ℕ → (T.algorithm D hD).State)
    (hnext : ∀ i, T.potential (H (i+1)).1 ≤ T.potential ((T.algorithm D hD).step (H i)).1)
    (hstable : ∀ i, T.stopped D (H i).1 → T.stopped D (H (i+1)).1) :
    T.stopped D (H (2*(16384*(A+1)^3*T.important.card/D^2+1))).1 :=
  (T.algorithm D hD).trace_stopped_after_cubic_budget H hnext hstable T.important.card D
    (16384*(A+1)^3) (by omega) (by positivity)
    (T.step_cubic_bounds_of_candidate D hD _ (T.live_depth_candidate_at_cutoff D hD A hdepth))

theorem output_card_live_late_entry (D : ℕ) (hD : 2 ≤ D) (A : ℕ)
    (hdepth : ∀ p ∈ T.important, D < T.distance ∅ p.1 p.2 → T.liveLateEntryDepth ∅ p.1 p.2 ≤ A) :
    (T.output D hD).card ≤ 2*(16384*(A+1)^3*T.important.card/D^2+1) :=
  (T.algorithm D hD).final_card_of_stopped_at _ (T.stopped_after_live_late_entry_budget D hD A hdepth)

theorem shortcuts_card_live_late_entry (D : ℕ) (hD : 2 ≤ D) (A : ℕ) (hI : Fintype.card I ≤ 2*D^2)
    (hdepth : ∀ p ∈ T.important, D < T.distance ∅ p.1 p.2 → T.liveLateEntryDepth ∅ p.1 p.2 ≤ A) :
    (T.shortcuts D hD).card ≤ (T.K+65536*(A+1)^3)*Fintype.card V+2 := by
  simpa only [← Nat.mul_assoc] using
    T.shortcuts_card_of_output_budget D hD (16384*(A+1)^3) hI (T.output_card_live_late_entry D hD A hdepth)

end GreedyShortcuts.ChainDistance.Context
