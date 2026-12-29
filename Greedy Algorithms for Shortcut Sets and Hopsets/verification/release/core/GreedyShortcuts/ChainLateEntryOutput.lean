import GreedyShortcuts.ChainLateEntryDepth
import GreedyShortcuts.FiniteThresholdDecay

/-! A full-run size bound for Algorithm 2 from the original late-entry
depths of demanding pairs at its initial state. -/
namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

theorem step_cubic_bounds_of_candidate (D : ℕ) (hD : 2 ≤ D) (C : ℕ)
    (hcubic : ∀ H ⊆ candidates T.G, ∀ p ∈ T.important, D < T.distance H p.1 p.2 →
      ∃ e ∈ candidates T.G, (T.distance H p.1 p.2)^3 ≤
        C*(T.potential H - T.potential (insert e H)))
    (X : (T.algorithm D hD).State) (hbad : ¬T.stopped D X.1) :
    let drop := T.potential X.1 - T.potential ((T.algorithm D hD).step X).1
    (T.potential X.1)^3 ≤ C*T.important.card^3*drop ∧ D^3 ≤ C*drop := by
  classical
  let B := T.algorithm D hD
  have hba : ¬B.stopped X.1 := hbad
  simp only [stopped, not_forall, not_le] at hbad
  obtain ⟨q,hq,hfar⟩ := hbad
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image T.important
    (fun st => T.distance X.1 st.1 st.2) ⟨q,hq⟩
  let L := T.distance X.1 p.1 p.2
  have hfar' : D < L := hfar.trans_le (hmax q hq)
  obtain ⟨e,he,hg⟩ := hcubic X.1 X.2 p hp hfar'
  have hbest := B.bestEdge_max_drop X hba e he
  have hnext : (B.step X).1 = insert (B.bestEdge X hba).1 X.1 := by
    simp only [FiniteThresholdGreedy.System.step, dite_eq_left hba]
  have hdrop : L^3 ≤ C*(T.potential X.1 - T.potential (B.step X).1) := by
    rw [hnext]
    exact hg.trans (Nat.mul_le_mul_left C hbest)
  have hsum : T.potential X.1 ≤ T.important.card*L := by
    unfold potential
    calc
      _ ≤ ∑ _st ∈ T.important, L := Finset.sum_le_sum (fun st hst => hmax st hst)
      _ = _ := by simp
  dsimp only
  refine ⟨?_,(Nat.pow_le_pow_left hfar'.le 3).trans hdrop⟩
  calc
    _ ≤ (T.important.card*L)^3 := Nat.pow_le_pow_left hsum 3
    _ = T.important.card^3*L^3 := by rw [mul_pow]
    _ ≤ T.important.card^3*(C*(T.potential X.1-T.potential (B.step X).1)) := Nat.mul_le_mul_left _ hdrop
    _ = _ := by dsimp [B]; ring

theorem stopped_after_original_cubic_budget (D : ℕ) (hD : 2 ≤ D) (C : ℕ) (hC : 0 < C)
    (hcubic : ∀ H ⊆ candidates T.G, ∀ p ∈ T.important, D < T.distance H p.1 p.2 →
      ∃ e ∈ candidates T.G, (T.distance H p.1 p.2)^3 ≤
        C*(T.potential H - T.potential (insert e H))) :
    T.stopped D ((T.algorithm D hD).run (2*(C*T.important.card/D^2+1))).1 :=
  (T.algorithm D hD).stopped_after_cubic_budget T.important.card D C (by omega)
    hC (T.step_cubic_bounds_of_candidate D hD C hcubic)

/-- The original run stops within an explicit linear budget when the
initially violating demands have bounded original late-entry depth. -/
theorem stopped_after_late_entry_budget (D : ℕ) (hD : 2 ≤ D) (A : ℕ)
    (hdepth : ∀ p ∈ T.important, D < T.distance ∅ p.1 p.2 → T.lateEntryDepth p.1 p.2 ≤ A) :
    T.stopped D ((T.algorithm D hD).run (2*(16384*(A+1)^3*T.important.card/D^2+1))).1 := by
  apply T.stopped_after_original_cubic_budget D hD (16384*(A+1)^3) (by positivity)
  intro H hH p hp hfar
  have hinit := hfar.trans_le (T.distance_antitone p.1 p.2 (empty_subset H))
  exact T.exists_cubic_drop_of_depth hH hp _ A (by omega) le_rfl (hdepth p hp hinit)

theorem output_card_late_entry (D : ℕ) (hD : 2 ≤ D) (A : ℕ)
    (hdepth : ∀ p ∈ T.important, D < T.distance ∅ p.1 p.2 → T.lateEntryDepth p.1 p.2 ≤ A) :
    (T.output D hD).card ≤ 2*(16384*(A+1)^3*T.important.card/D^2+1) :=
  (T.algorithm D hD).final_card_of_stopped_at _ (T.stopped_after_late_entry_budget D hD A hdepth)

theorem shortcuts_card_of_output_budget (D : ℕ) (hD : 2 ≤ D) (C : ℕ) (hI : Fintype.card I ≤ 2*D^2)
    (hout : (T.output D hD).card ≤ 2*(C*T.important.card/D^2+1)) :
    (T.shortcuts D hD).card ≤ (T.K+4*C)*Fintype.card V+2 := by
  let n := Fintype.card V
  have hbound := (T.important_card).trans (Nat.mul_le_mul_left n hI)
  have hm := Nat.div_le_div_right (c := D^2) (Nat.mul_le_mul_left C hbound)
  rw [show C*(n*(2*D^2)) = (2*C*n)*D^2 by ring, Nat.mul_div_cancel _ (pow_pos (by omega) _)] at hm
  have hcard := (Finset.card_union_le T.base (T.output D hD)).trans
    (Nat.add_le_add (ChainNormalization.union_card_le T.chains T.disjoint T.witnesses) hout)
  change (T.shortcuts D hD).card ≤ T.K*n+2*(C*T.important.card/D^2+1) at hcard
  exact hcard.trans (by nlinarith)

theorem shortcuts_card_late_entry (D : ℕ) (hD : 2 ≤ D) (A : ℕ) (hI : Fintype.card I ≤ 2*D^2)
    (hdepth : ∀ p ∈ T.important, D < T.distance ∅ p.1 p.2 → T.lateEntryDepth p.1 p.2 ≤ A) :
    (T.shortcuts D hD).card ≤ (T.K+65536*(A+1)^3)*Fintype.card V+2 := by
  simpa only [← Nat.mul_assoc] using
    T.shortcuts_card_of_output_budget D hD (16384*(A+1)^3) hI (T.output_card_late_entry D hD A hdepth)

end GreedyShortcuts.ChainDistance.Context
