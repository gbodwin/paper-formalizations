import OccBound
open Finset
namespace GraphRegularity.Occ
open GraphRegularity.RefineRun GraphRegularity.Uniform
variable {V : Type} {n : ℕ} [Fintype V] [Nonempty V]
variable {G : Graph V} {Q : Mat V → Cut V} {c : Config V n}

theorem calls_strong (ok : Correct c G Q) (h : c.strong = true) (k : ℕ) :
    (Occ.run c k).calls = ∑ i ∈ range k,
      Fintype.card ((iterate G c.α Q i).J × (iterate G c.α Q i).J) := by
  induction k with
  | zero => simp [Occ.run]
  | succ i ih =>
    have a := size_eq _ (live ok i)
    rw [track,ite_eq_left h] at a
    rw [Occ.run,sum_range_succ]
    dsimp only
    rw [ih,Fintype.card_prod]
    exact congrArg (_ + ·) (show (tick c (Occ.run c i).current).calls = _ by
      unfold tick; dsimp only; rw [ite_eq_left h,a])

theorem calls_weak (c : Config V n) (h : c.strong = false) (k : ℕ) :
    (Occ.run c k).calls = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Occ.run]
    dsimp only
    rw [ih]
    simp [tick,h]

theorem calibration_calls (e : V ≃ Fin n) {A : Table V} {q : Table V → Cut V} (U : ℕ)
    (hg : RefineRun.lift A = G.adj) (impl : ∀ D, q D = Q (RefineRun.lift D))
    (b : Bool) (η : ℚ) (k : ℕ) :
    (generate e q U A b η k).calls = Calibration.scheduled G Q b η k := by
  unfold generate Calibration.scheduled
  have he : 0 < (η:ℝ) ↔ 0 < η := Rat.cast_pos
  simp only [he]
  split
  next h =>
    unfold requests
    split
    · cases b
      · exact calls_weak (setup e q U A false η) rfl _
      · have w := calls_strong (valid e U hg impl true h.2) rfl k
        simp only [setup,padding_eq] at w
        exact w
    · rfl
  · rfl

theorem solve_calls (e : V ≃ Fin n) {A : Table V} {q : Table V → Cut V} (U : ℕ)
    (hg : RefineRun.lift A = G.adj) (impl : ∀ D, q D = Q (RefineRun.lift D))
    (b : Bool) (a C ε : ℚ) (s : ℕ) :
    (solve e q U A b a C ε s).calls =
      Calibration.scheduled G Q b (Calibration.tolerance G a C ε)
        (if b then Calibration.strongSteps ε s else Calibration.weakSteps ε s) := by
  unfold solve charge
  dsimp only
  rw [calibration_calls e U hg impl,tolerance_eq hg]
  cases b
  · rw [(depth_eq _ _).1]; rfl
  · rw [(depth_eq _ _).2]; rfl
end GraphRegularity.Occ
