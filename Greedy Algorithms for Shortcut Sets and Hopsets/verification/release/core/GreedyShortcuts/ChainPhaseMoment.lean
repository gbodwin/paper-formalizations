import GreedyShortcuts.ChainUnsaturatedSharp
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Unconditional active-phase accounting for the original potential.
The cubic moment and quadratic floor hold for every maximizing tie rule.
This supplies the weaker phase exponent without a large entry-cone or
late-entry-depth parameter. -/
namespace GreedyShortcuts.ChainDistance.Context

open DirectedPaths Finset

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
variable (T : ChainDistance.Context V I)

/-- A monotone trajectory that maximizes the raw drop at every active state
reaches threshold `Q`. The budget counts only unsaturated pairs at the
phase's starting state. No bound on its starting maximum is required. -/
theorem trace_stopped_moment (H : ℕ → Finset (V × V)) (Q R : ℕ)
    (hQ : 2 ≤ Q) (hR : 0 < R) (hscale : R^3 ≤ Q^2)
    (hlegal : ∀ i, H i ⊆ candidates T.G) (hmono : Monotone H)
    (hbest : ∀ i, ¬ T.stopped Q (H i) → ∀ e ∈ candidates T.G,
      T.potential (H (i+1)) ≤ T.potential (insert e (H i))) :
    T.stopped Q (H (2*(256*(T.unsaturated (H 0)).card/R^2+1))) := by
  classical
  let A := T.algorithm Q hQ
  let E := fun i => if T.stopped Q (H i) then 0 else T.excessPotential (H i)
  let S := (T.unsaturated (H 0)).card
  have hE (i : ℕ) : E i ≤ T.excessPotential (H i) := by
    dsimp [E]
    split_ifs <;> omega
  have hE_mono : Antitone E := by
    intro i j hij
    by_cases hi : T.stopped Q (H i)
    · have hj := T.stopped_mono _ (hmono hij) hi
      simp only [E, ite_eq_left hi, ite_eq_left hj, Nat.le_refl]
    · rw [show E i = T.excessPotential (H i) by simp [E,hi]]
      exact (hE j).trans (T.excessPotential_antitone (hmono hij))
  have hd (i : ℕ) (hi : ¬ T.stopped Q (H i)) :
      T.excessPotential (H i) - T.excessPotential (A.step ⟨H i,hlegal i⟩).1 ≤
        E i - E (i+1) := by
    let X : A.State := ⟨H i,hlegal i⟩
    have hbad : ¬ A.stopped X.1 := hi
    have hb := hbest i hi (A.bestEdge X hbad).1 (A.bestEdge X hbad).2.1
    have hp : T.potential (H (i+1)) ≤ T.potential (A.step X).1 := by
      simpa only [FiniteThresholdGreedy.System.step,dite_eq_left hbad] using hb
    rw [T.potential_eq_floor_add_excess,T.potential_eq_floor_add_excess] at hp
    rw [show E i = T.excessPotential (H i) by simp [E,hi]]
    exact Nat.sub_le_sub_left ((hE (i+1)).trans (Nat.le_of_add_le_add_left hp)) _
  have hcube (i : ℕ) : (E i)^3 ≤ 256*S^3*(E i-E (i+1)) := by
    by_cases hi : T.stopped Q (H i)
    · simp [E,hi]
    · have he : E i = T.excessPotential (H i) := by simp [E,hi]
      have hc := T.step_excess_cubed Q hQ ⟨H i,hlegal i⟩ hi
      have hu : (T.unsaturated (H i)).card ≤ S :=
        Finset.card_le_card (T.unsaturated_antitone (hmono (Nat.zero_le i)))
      calc
        (E i)^3 = (T.excessPotential (H i))^3 := congrArg (fun k : ℕ => k^3) he
        _ ≤ _ := hc.trans (Nat.mul_le_mul
          (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hu 3)) (hd i hi))
  have hfloor (i : ℕ) (hi : 0 < E i) : Q^2 ≤ 25*(E i-E (i+1)) := by
    have hbad : ¬ T.stopped Q (H i) := by
      intro hb
      simp [E,hb] at hi
    by_cases hlarge : 3 ≤ Q
    · have hq := (T.step_squared_bounds Q hlarge ⟨H i,hlegal i⟩ hbad).2
      rw [← T.excess_drop_eq] at hq
      exact hq.trans (Nat.mul_le_mul_left 25 (hd i hbad))
    · have hp := A.step_potential_lt ⟨H i,hlegal i⟩ hbad
      change T.potential (A.step ⟨H i,hlegal i⟩).1 < T.potential (H i) at hp
      rw [T.potential_eq_floor_add_excess,T.potential_eq_floor_add_excess] at hp
      have hgain := hd i hbad
      rw [show Q = 2 by omega]
      omega
  let rounds := 2*(256*S/R^2+1)
  have hz : E rounds = 0 :=
    FinitePotential.zero_after_cubic_floor E S Q R hR hscale hE_mono hcube hfloor
  by_contra hbad
  have hb : ¬ T.stopped Q (H rounds) := hbad
  have hp := A.step_potential_lt ⟨H rounds,hlegal rounds⟩ hb
  change T.potential (A.step ⟨H rounds,hlegal rounds⟩).1 < T.potential (H rounds) at hp
  rw [T.potential_eq_floor_add_excess,T.potential_eq_floor_add_excess] at hp
  simp only [E,ite_eq_right hb] at hz
  omega

/-- The unconditional moment budget on a phase of the original algorithm.
Set `Q = L/2` and `R = floor (Q^(2/3))` for its asymptotic phase bound. -/
theorem run_half_phase_stopped_moment (D : ℕ) (hD : 2 ≤ D) (L R start : ℕ)
    (hcut : D ≤ L/2) (hR : 0 < R) (hscale : R^3 ≤ (L/2)^2) :
    let A := T.algorithm D hD
    let S := (T.unsaturated (A.run start).1).card
    T.stopped (L/2) (A.run (start+2*(256*S/R^2+1))).1 := by
  let A := T.algorithm D hD
  let H := fun i => (A.run (start+i)).1
  have hnext (i : ℕ) : H (i+1) = (A.step (A.run (start+i))).1 := by
    simp only [H,Nat.add_succ,FiniteThresholdGreedy.System.run_succ]
  have hm : Monotone H := monotone_nat_of_le_succ (fun i => by
    rw [hnext]
    exact A.subset_step _)
  have hb (i : ℕ) (hi : ¬ T.stopped (L/2) (H i)) (e : V × V) (he : e ∈ candidates T.G) :
      T.potential (H (i+1)) ≤ T.potential (insert e (H i)) := by
    let X := A.run (start+i)
    have hbad : ¬ A.stopped X.1 := fun h => hi (fun st hs => (h st hs).trans hcut)
    rw [hnext]
    change A.potential (A.step X).1 ≤ A.potential (insert e X.1)
    simpa only [FiniteThresholdGreedy.System.step,dite_eq_left hbad,X,H] using
      (A.bestEdge X hbad).2.2 e he
  simpa only [H,Nat.add_zero,A] using
    T.trace_stopped_moment H (L/2) R (hD.trans hcut) hR hscale
      (fun i => (A.run (start+i)).2) hm hb

theorem phaseRoot_bounds (Q : ℕ) (hQ : 0 < Q) :
    let R := Nat.nthRoot 3 (Q^2)
    0 < R ∧ R^3 ≤ Q^2 ∧ Q^2 < 8*R^3 := by
  let R := Nat.nthRoot 3 (Q^2)
  have h0 : (3 : ℕ) ≠ 0 := by decide
  have hR : 1 ≤ R := (Nat.le_nthRoot_iff h0).mpr (by
    rw [one_pow]
    exact Nat.succ_le_iff.mpr (pow_pos hQ 2))
  have hbelow : R^3 ≤ Q^2 := Nat.pow_nthRoot_le (.inl h0)
  have habove : Q^2 < (R+1)^3 := Nat.lt_pow_nthRoot_add_one h0 _
  refine ⟨hR,hbelow,habove.trans_le ?_⟩
  calc
    (R+1)^3 ≤ (2*R)^3 := Nat.pow_le_pow_left (by omega) _
    _ = 8*R^3 := by ring

theorem run_half_phase_stopped_moment_root (D : ℕ) (hD : 2 ≤ D) (L start : ℕ)
    (hcut : D ≤ L/2) :
    let A := T.algorithm D hD
    let R := Nat.nthRoot 3 ((L/2)^2)
    let S := (T.unsaturated (A.run start).1).card
    T.stopped (L/2) (A.run (start+2*(256*S/R^2+1))).1 := by
  have h := phaseRoot_bounds (L/2) (by omega)
  exact T.run_half_phase_stopped_moment D hD L _ start hcut h.1 h.2.1

end GreedyShortcuts.ChainDistance.Context
