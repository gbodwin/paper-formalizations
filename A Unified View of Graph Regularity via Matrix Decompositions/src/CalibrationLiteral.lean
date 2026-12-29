import CalibrationPartitions
import Scale19
import GraphRegularity.Unconditional

noncomputable section
open scoped Classical
namespace GraphRegularity.Calibration
open GraphRegularity.Uniform
variable {V : Type} [Fintype V]

/-- Every listed part of a nonempty input is occupied. -/
theorem construct_realized [Nonempty V] (G : Graph V) (Q : Mat V → Cut V)
    (strong : Bool) (η : ℝ) (h : ℕ) :
    Function.Surjective (construct G Q strong η h).1.f := by
  unfold construct
  by_cases ok : 0 < h ∧ 0 < η
  · rw [dite_eq_left ok,run]
    by_cases hs : h < Fintype.card V
    · rw [ite_eq_left hs]
      cases strong
      · exact (realized G (pad V η) Q (bestWeak G (pad V η) Q h ok.1)).2
      · exact (realized G (pad V η) Q (bestRound G (pad V η) Q h ok.1)).1
    · rw [ite_eq_right hs]
      exact fun v => ⟨v,rfl⟩
  · rw [dite_eq_right ok]
    exact (realized G η Q 0).1

def cap (ε : ℝ) := ⌊1 / ε^2⌋₊

theorem floor_ok (ε : ℝ) : 1 / ε^2 ≤ 1 * ((cap ε : ℝ) + 1) := by
  rw [one_mul]
  exact (Nat.lt_floor_add_one _).le

variable (G : Graph V) {C ε : ℝ}

theorem enlarge {r : ℕ} (pr : ∃ d, Pseudo G.adj d r (C * W G)) :
    ∃ d, Pseudo G.adj d r (max 1 C * W G) := by
  obtain ⟨d,hd,h⟩ := pr
  exact ⟨d,hd,h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (weight_nonneg G))⟩

/-- Literal weak cap with a floor-length promise, without an oracle hypothesis.
The finite maximizer used for this existence statement may take exponential time. -/
theorem theorem4_weak (he : 0 < ε)
    (pr : ∃ d, Pseudo G.adj d (cap ε) (C * W G)) :
    ∃ (J : Type) (_ : Fintype J) (f : V → J) (H : Graph V),
      Function.Surjective f ∧ Fintype.card J ≤ 2 ^ ⌊1 / ε^2⌋₊ ∧ ConstantOn f H ∧
      ∀ D, |rect (G.adj - H.adj) D| ≤ 68 * max 1 C * ε * W G := by
  rcases isEmpty_or_nonempty V with hem|hn
  · refine ⟨V,inferInstance,id,G,Function.surjective_id,by simp,
      fun p q h k => congrArg G.edge (Prod.ext h k),fun D => ?_⟩
    simp [rect,W,Calibrated.weight,total]
  let Q := Dynamic.enumerate (V:=V)
  let η := tolerance G 1 (max 1 C) ε
  let h := weakSteps ε (cap ε)
  let Y := construct G Q false η h
  obtain ⟨_,size,hf,err⟩ :=
    weak G Q he le_rfl (le_max_left _ _) (floor_ok ε) (enlarge G pr) le_rfl Dynamic.exact_ordinary
  refine ⟨Y.1.J,inferInstance,Y.1.f,Y.2,construct_realized _ _ _ _ _,size,hf,fun D => ?_⟩
  apply (err D).trans_eq
  unfold tolerance
  ring

/-- Literal strong cap with the same tower height in the input promise and
output bound. The algorithmic variant is Calibration.strong. -/
theorem theorem4_strong (he : 0 < ε)
    (pr : ∃ d, Pseudo G.adj d (tw (cap ε)) (C * W G)) :
    ∃ (J : Type) (_ : Fintype J) (f : V → J) (H : Graph V),
      Function.Surjective f ∧ Fintype.card J ≤ tw ⌊1 / ε^2⌋₊ ∧ ConstantOn f H ∧
      ∀ D, Within f D → tests (G.adj - H.adj) D ≤ 44 * max 1 C * ε * W G := by
  rcases isEmpty_or_nonempty V with hem|hn
  · refine ⟨V,inferInstance,id,G,Function.surjective_id,by simp,
      fun p q h k => congrArg G.edge (Prod.ext h k),fun D _ => ?_⟩
    simp [tests,W,Calibrated.weight,total]
  let Q := Dynamic.enumerate (V:=V)
  let η := tolerance G 1 (max 1 C) ε
  let h := strongSteps ε (cap ε)
  let Y := construct G Q true η h
  obtain ⟨_,size,hf,err⟩ :=
    strong G Q he le_rfl (le_max_left _ _) (floor_ok ε) (enlarge G pr) le_rfl Dynamic.exact_ordinary
  refine ⟨Y.1.J,inferInstance,Y.1.f,Y.2,construct_realized _ _ _ _ _,size,hf,fun D hD => ?_⟩
  apply (err D hD).trans_eq
  unfold tolerance
  ring

end GraphRegularity.Calibration
