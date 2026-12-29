import GreedyShortcuts.ChainLatestTailMoment
import GreedyShortcuts.ChainPhaseMoment
import GreedyShortcuts.FiniteShiftedCubicPhase

/-! An active-phase size bound with separate counts for actual unresolved
demands and the reduced set of covered comparison edges. -/

namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- Any finite account budget built from a shifted cubic moment and a raw
payment floor applies to the original maximizing trajectory. -/
theorem trace_stopped_of_cubic_excess_budget (H : ℕ → Finset (V × V))
    (Q rounds K reserve payment factor : ℕ) (hQ : 2 ≤ Q)
    (hlegal : ∀ i, H i ⊆ candidates T.G) (hmono : Monotone H)
    (hbest : ∀ i, ¬ T.stopped Q (H i) → ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i)))
    (hmoment : ∀ i, ¬ T.stopped Q (H i) → ∀ M,
      (∀ e ∈ candidates T.G, T.potential (H i)-T.potential (insert e (H i)) ≤ M) →
      (T.excessPotential (H i)-reserve)^3 ≤ K*M)
    (hpayment : ∀ i, ¬ T.stopped Q (H i) → ∃ e ∈ candidates T.G,
      payment ≤ factor*(T.potential (H i)-T.potential (insert e (H i))))
    (hbudget : ∀ E : ℕ → ℕ, Antitone E →
      (∀ i, (E i-reserve)^3 ≤ K*(E i-E (i+1))) →
      (∀ i, 0 < E i → payment ≤ factor*(E i-E (i+1))) → E rounds = 0) :
    T.stopped Q (H rounds) := by
  classical
  let A := T.algorithm Q hQ
  let E := fun i => if T.stopped Q (H i) then 0 else T.excessPotential (H i)
  have hE (i : ℕ) : E i ≤ T.excessPotential (H i) := by
    dsimp [E]
    split_ifs <;> omega
  have hE_mono : Antitone E := by
    intro i j hij
    by_cases hi : T.stopped Q (H i)
    · have hj := T.stopped_mono _ (hmono hij) hi
      simp only [E,ite_eq_left hi,ite_eq_left hj,Nat.le_refl]
    · rw [show E i = T.excessPotential (H i) by simp [E,hi]]
      exact (hE j).trans (T.excessPotential_antitone (hmono hij))
  have hraw (i : ℕ) (hi : ¬ T.stopped Q (H i)) (e : V × V) (he : e ∈ candidates T.G) :
      T.potential (H i) - T.potential (insert e (H i)) ≤ E i-E (i+1) := by
    have h := hbest i hi e he
    rw [T.potential_eq_floor_add_excess,T.potential_eq_floor_add_excess] at h
    rw [← T.excess_drop_eq,show E i = T.excessPotential (H i) by simp [E,hi]]
    exact Nat.sub_le_sub_left ((hE (i+1)).trans (Nat.le_of_add_le_add_left h)) _
  have hcube (i : ℕ) : (E i-reserve)^3 ≤ K*(E i-E (i+1)) := by
    by_cases hi : T.stopped Q (H i)
    · simp [E,hi]
    · exact (Nat.pow_le_pow_left (Nat.sub_le_sub_right (hE i) reserve) 3).trans
        (hmoment i hi _ (hraw i hi))
  have hfloor (i : ℕ) (hi : 0 < E i) : payment ≤ factor*(E i-E (i+1)) := by
    have hbad : ¬ T.stopped Q (H i) := by
      intro hb
      simp [E,hb] at hi
    obtain ⟨e,he,hgain⟩ := hpayment i hbad
    exact hgain.trans (Nat.mul_le_mul_left factor (hraw i hbad e he))
  have hz : E rounds = 0 := hbudget E hE_mono hcube hfloor
  by_contra hbad
  have hp := A.step_potential_lt ⟨H rounds,hlegal rounds⟩ hbad
  change T.potential (A.step ⟨H rounds,hlegal rounds⟩).1 < T.potential (H rounds) at hp
  rw [T.potential_eq_floor_add_excess,T.potential_eq_floor_add_excess] at hp
  simp only [E,ite_eq_right hbad] at hz
  omega

/-- The original shifted moment with the quadratic active payment floor. -/
theorem trace_stopped_from_shifted_cubic (H : ℕ → Finset (V × V)) (Q R U K reserve : ℕ)
    (hQ : 2 ≤ Q) (hR : 0 < R)
    (hlegal : ∀ i, H i ⊆ candidates T.G) (hmono : Monotone H)
    (hbest : ∀ i, ¬ T.stopped Q (H i) → ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i)))
    (hmoment : ∀ i, ¬ T.stopped Q (H i) → ∀ M,
      (∀ e ∈ candidates T.G, T.potential (H i)-T.potential (insert e (H i)) ≤ M) →
      (T.excessPotential (H i)-reserve)^3 ≤ K*U^2*M) :
    T.stopped Q (H (K/R^2+1 + (25*(R*U+reserve)/Q^2+1))) := by
  apply T.trace_stopped_of_cubic_excess_budget H Q _ (K*U^2) reserve (Q^2) 25
    hQ hlegal hmono hbest hmoment
  · intro i hi
    let A := T.algorithm Q hQ
    let X : A.State := ⟨H i,hlegal i⟩
    have hx : ¬ A.stopped X.1 := hi
    refine ⟨(A.bestEdge X hx).1,(A.bestEdge X hx).2.1,?_⟩
    by_cases hlarge : 3 ≤ Q
    · simpa only [FiniteThresholdGreedy.System.step,dite_eq_left hx,A,X] using
        (T.step_squared_bounds Q hlarge ⟨H i,hlegal i⟩ hi).2
    · have hp := A.bestEdge_improves X hx
      change T.potential (insert (A.bestEdge X hx).1 (H i)) < T.potential (H i) at hp
      rw [show Q = 2 by omega]
      omega
  · intro E hm hc hf
    exact FinitePotential.zero_after_shifted_cubic_reserve E U K reserve Q R
      (by omega) hR hm hc hf

/-- Both counts come from the start of the phase. Each bound uses the
same actual raw maximizing transition, regardless of its endpoint types. -/
theorem trace_stopped_latestTail (H : ℕ → Finset (V × V)) (Q R : ℕ)
    (hQ : 2 ≤ Q) (hR : 0 < R)
    (hlegal : ∀ i, H i ⊆ candidates T.G) (hmono : Monotone H)
    (hbest : ∀ i, ¬ T.stopped Q (H i) → ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i))) :
    let U := (T.unsaturated (H 0)).card
    let K := (T.latestTailChoices (H 0)).card
    T.stopped Q (H (32*K/R^2+1 + (25*((R+3)*U)/Q^2+1))) := by
  let U := (T.unsaturated (H 0)).card
  let K := (T.latestTailChoices (H 0)).card
  change T.stopped Q (H (32*K/R^2+1 + (25*((R+3)*U)/Q^2+1)))
  rw [Nat.add_mul R 3 U]
  apply T.trace_stopped_from_shifted_cubic H Q R U (32*K) (3*U) hQ hR hlegal hmono hbest
  intro i _ M hcap
  have hu : (T.unsaturated (H i)).card ≤ U :=
    Finset.card_le_card (T.unsaturated_antitone (hmono (Nat.zero_le i)))
  have hk : (T.latestTailChoices (H i)).card ≤ K :=
    Finset.card_le_card (T.latestTailChoices_antitone (hmono (Nat.zero_le i)))
  have hshift : T.excessPotential (H i)-3*U ≤
      T.excessPotential (H i)-3*(T.unsaturated (H i)).card := by omega
  exact (Nat.pow_le_pow_left hshift 3).trans
    ((T.latestTail_shifted_excess_cubed (hlegal i) M hcap).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 32 hk)
        (Nat.pow_le_pow_left hu 2))))

/-- A segment of the original run is monotone and maximizes the raw
gain whenever the phase target is violated. -/
theorem run_segment_maximizes (D Q start : ℕ) (hD : 2 ≤ D) (hcut : D ≤ Q) :
    let A := T.algorithm D hD
    let H := fun i => (A.run (start+i)).1
    Monotone H ∧ ∀ i, ¬ T.stopped Q (H i) → ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i)) := by
  let A := T.algorithm D hD
  let H := fun i => (A.run (start+i)).1
  have hnext (i : ℕ) : H (i+1) = (A.step (A.run (start+i))).1 := by
    simp only [H,Nat.add_succ,FiniteThresholdGreedy.System.run_succ]
  have hm : Monotone H := monotone_nat_of_le_succ (fun i => by
    rw [hnext]
    exact A.subset_step _)
  refine ⟨hm,?_⟩
  intro i hi e he
  change T.potential (H (i+1)) ≤ T.potential (insert e (H i))
  let X := A.run (start+i)
  have hbad : ¬ A.stopped X.1 := fun h => hi (fun st hs => (h st hs).trans hcut)
  rw [hnext]
  change A.potential (A.step X).1 ≤ A.potential (insert e X.1)
  simpa only [FiniteThresholdGreedy.System.step,dite_eq_left hbad,X,H] using
    (A.bestEdge X hbad).2.2 e he

/-- This is the same unrestricted algorithm, with the same stopping
cutoff and any admissible phase start. -/
theorem run_half_phase_stopped_latestTail (D : ℕ) (hD : 2 ≤ D) (L R start : ℕ)
    (hcut : D ≤ L/2) (hR : 0 < R) :
    let A := T.algorithm D hD
    let U := (T.unsaturated (A.run start).1).card
    let K := (T.latestTailChoices (A.run start).1).card
    T.stopped (L/2) (A.run (start+(32*K/R^2+1 + (25*((R+3)*U)/(L/2)^2+1)))).1 := by
  let A := T.algorithm D hD
  let H := fun i => (A.run (start+i)).1
  obtain ⟨hm,hb⟩ := T.run_segment_maximizes D (L/2) start hD hcut
  simpa only [H,Nat.add_zero,A] using
    T.trace_stopped_latestTail H (L/2) R (hD.trans hcut) hR
      (fun i => (A.run (start+i)).2) hm hb

/-- The printed phase scale holds when the latest-tail count times the
square of the halving target is at most a fixed multiple of the unresolved count. -/
theorem run_half_phase_stopped_small_latestTail (D : ℕ) (hD : 2 ≤ D) (L A start : ℕ)
    (hcut : D ≤ L/2)
    (hK : (T.latestTailChoices ((T.algorithm D hD).run start).1).card * (L/2)^2 ≤
      A * (T.unsaturated ((T.algorithm D hD).run start).1).card) :
    let U := (T.unsaturated ((T.algorithm D hD).run start).1).card
    T.stopped (L/2) ((T.algorithm D hD).run (start+((32*A+100)*U/(L/2)^2+2))).1 := by
  let alg := T.algorithm D hD
  let Q := L/2
  let U := (T.unsaturated (alg.run start).1).card
  let K := (T.latestTailChoices (alg.run start).1).card
  have hQ : 0 < Q := (by omega : 0 < L/2)
  change K*Q^2 ≤ A*U at hK
  have hbound : 32*K + 100*U/Q^2 ≤ (32*A+100)*U/Q^2 := by
    apply (Nat.le_div_iff_mul_le (pow_pos hQ 2)).mpr
    calc
      _ = 32*(K*Q^2) + (100*U/Q^2)*Q^2 := by ring
      _ ≤ 32*(A*U) + 100*U := Nat.add_le_add (Nat.mul_le_mul_left 32 hK)
        (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  have hs : T.stopped Q (alg.run (start+(32*K+1+(100*U/Q^2+1)))).1 := by
    have h := T.run_half_phase_stopped_latestTail D hD L 1 start hcut Nat.one_pos
    simp only [Nat.one_pow,Nat.div_one,Nat.reduceAdd] at h
    change T.stopped Q (alg.run (start+(32*K+1+(25*(4*U)/Q^2+1)))).1 at h
    rwa [show 25*(4*U) = 100*U by ring] at h
  have hmono : Monotone (fun i => (alg.run i).1) :=
    monotone_nat_of_le_succ (fun i => by
      rw [FiniteThresholdGreedy.System.run_succ]
      exact alg.subset_step _)
  change T.stopped Q (alg.run (start+((32*A+100)*U/Q^2+2))).1
  have hr : start+(32*K+1+(100*U/Q^2+1)) ≤ start+((32*A+100)*U/Q^2+2) := by omega
  exact T.stopped_mono _ (hmono hr) hs

end GreedyShortcuts.ChainDistance.Context
