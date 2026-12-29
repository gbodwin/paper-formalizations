import GreedyShortcuts.ChainLateEntryDepth
import GreedyShortcuts.ChainPhaseBudget

/-! Phase length for the literal Algorithm 2 objective at bounded original
late-entry depth. The entry cone itself can contain quadratically many chains. -/
namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem phase_cubic_of_candidate {H : Finset (V × V)} (L C : ℕ)
    (hcubic : ∃ e ∈ candidates T.G, (L/2+1)^3 ≤ C*(T.potential H - T.potential (insert e H))) :
    ∃ e ∈ candidates T.G, L^3 ≤ 8*C*(T.potential H - T.potential (insert e H)) := by
  obtain ⟨e,he,hg⟩ := hcubic
  have hM : L ≤ 2*(L/2+1) := by omega
  refine ⟨e,he,?_⟩
  calc
    _ ≤ (2*(L/2+1))^3 := Nat.pow_le_pow_left hM 3
    _ = 8*(L/2+1)^3 := by ring
    _ ≤ 8*(C*(T.potential H - T.potential (insert e H))) := Nat.mul_le_mul_left _ hg
    _ = _ := by ring

private theorem phase_depth_candidate {H : Finset (V × V)} (hH : H ⊆ candidates T.G)
    {s t : V} (hst : (s,t) ∈ T.important) (L A : ℕ) (hL : 4 ≤ L)
    (hfar : L/2 < T.distance H s t) (hdepth : T.lateEntryDepth s t ≤ A) :
    ∃ e ∈ candidates T.G, L^3 ≤ 131072*(A+1)^3*(T.potential H - T.potential (insert e H)) := by
  simpa only [← Nat.mul_assoc] using T.phase_cubic_of_candidate L (16384*(A+1)^3)
    (T.exists_cubic_drop_of_depth hH hst (L/2+1) A (by omega) (Nat.succ_le_iff.mpr hfar) hdepth)

theorem late_entry_phase_budget (H : ℕ → Finset (V × V)) (L A steps : ℕ)
    (hL : 4 ≤ L) (hstart : T.stopped L (H 0))
    (hlegal : ∀ i < steps, H i ⊆ candidates T.G)
    (hbest : ∀ i < steps, ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i)))
    (hactive : ∀ i < steps, ∃ st ∈ T.important,
      L/2 < T.distance (H i) st.1 st.2 ∧ T.lateEntryDepth st.1 st.2 ≤ A) :
    steps*L^2 ≤ 131072*(A+1)^3*T.important.card := by
  have h := T.phase_budget_of_candidate H L (131072*(A+1)^3) (L^3) steps hstart hbest (by
    intro i hi
    obtain ⟨⟨s,t⟩,hst,hfar,hdepth⟩ := hactive i hi
    exact T.phase_depth_candidate (hlegal i hi) hst L A hL hfar hdepth)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L by omega)
  simpa only [show steps*L^2*L = steps*L^3 by ring] using h

theorem run_late_entry_phase_stopped (D : ℕ) (hD : 2 ≤ D) (L A start : ℕ)
    (hcut : D ≤ L/2)
    (hdepth : ∀ st ∈ T.important, L/2 < T.distance ((T.algorithm D hD).run start).1 st.1 st.2 →
      T.lateEntryDepth st.1 st.2 ≤ A)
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
      exact T.phase_depth_candidate hH hst L A (by omega) hfar (hdepth (s,t) hst hfirst))
  dsimp only at h ⊢
  rwa [show L^3 = L^2*L by ring, Nat.mul_div_mul_right _ _ hL] at h

end GreedyShortcuts.ChainDistance.Context
