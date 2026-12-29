import OccCalls
namespace GraphRegularity.Occ
open GraphRegularity.RefineRun
variable {V : Type} {n : ℕ} [Fintype V] [Nonempty V]
variable (e : V ≃ Fin n) {A : Table V} {G : Graph V} {q : Table V → Cut V} (U : ℕ)
variable {κ : ℕ} {C ε : ℚ}

def count (ε : ℚ) := ⌊1/ε^2⌋₊

theorem count_eq (ε : ℚ) : count ε = Calibration.cap ε := by
  have h : ((1/ε^2:ℚ):ℝ) = 1/(ε:ℝ)^2 := by rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow]
  unfold Calibration.cap
  rw [← h]
  exact (DPTime.floor_transfer _).symm

/-- Exact inverse-square promise specialization. Three extra charges
for the rational square, division and floor and one for the maximum. -/
def literal (e : V ≃ Fin n) (q : Table V → Cut V) (U : ℕ) (A : Table V) (b : Bool)
    (C ε : ℚ) := charge (solve e q U A b 1 (max 1 C) ε (count ε)) 4

theorem literal_weak (hg : RefineRun.lift A = G.adj) (hk : 0 < κ) (hq : OracleOK q κ)
    (he : 0 < (ε:ℝ))
    (pr : ∃ d, Pseudo G.adj d (Calibration.cap ε) (C * Calibration.W G)) :
    let Y := literal e q U A false C ε
    Y.calls ≤ n ∧ Y.cost ≤ localCost n + n*U + 4 ∧
    Y.partition.k ≤ 2^⌊1/(ε:ℝ)^2⌋₊ ∧
    Weak G Y (68 * κ * max 1 (C:ℝ) * ε * Calibration.W G) := by
  obtain ⟨calls,cost⟩ := Occ.weak_cost e q U A 1 (max 1 C) ε (count ε)
  refine ⟨calls,Nat.add_le_add_right cost _,?_⟩
  have h := Occ.weak e U hg hk hq he (a:=1) (C:=max 1 C) (s:=count ε)
    (by simp) (by simp) (by rw [count_eq,Rat.cast_one]; exact Calibration.floor_ok _)
    (by rw [count_eq,Rat.cast_max,Rat.cast_one]; exact Calibration.enlarge _ pr)
  refine ⟨h.1,?_⟩
  have r : 68 * κ * max 1 (C:ℝ) * ε * Calibration.W G =
      κ * (17 * Calibration.tolerance G (1:ℚ) ((max 1 C:ℚ):ℝ) ε) := by
    rw [Calibration.tolerance,Rat.cast_max,Rat.cast_one]
    ring
  rw [r]
  exact h.2

theorem literal_strong (hg : RefineRun.lift A = G.adj) (hk : 0 < κ) (hq : OracleOK q κ)
    (he : 0 < (ε:ℝ))
    (pr : ∃ d, Pseudo G.adj d (tw (Calibration.cap ε)) (C * Calibration.W G)) :
    let Y := literal e q U A true C ε
    Y.calls ≤ n^3 ∧ Y.cost ≤ localCost n + n^3*U + 4 ∧
    Y.partition.k ≤ tw ⌊1/(ε:ℝ)^2⌋₊ ∧
    Strong G Y (44 * κ * max 1 (C:ℝ) * ε * Calibration.W G) := by
  obtain ⟨calls,cost⟩ := Occ.strong_cost e q U A 1 (max 1 C) ε (count ε)
  refine ⟨calls,Nat.add_le_add_right cost _,?_⟩
  have h := Occ.strong e U hg hk hq he (a:=1) (C:=max 1 C) (s:=count ε)
    (by simp) (by simp) (by rw [count_eq,Rat.cast_one]; exact Calibration.floor_ok _)
    (by rw [count_eq,Rat.cast_max,Rat.cast_one]; exact Calibration.enlarge _ pr)
  refine ⟨h.1,?_⟩
  have r : 44 * κ * max 1 (C:ℝ) * ε * Calibration.W G =
      κ * (11 * Calibration.tolerance G (1:ℚ) ((max 1 C:ℚ):ℝ) ε) := by
    rw [Calibration.tolerance,Rat.cast_max,Rat.cast_one]
    ring
  rw [r]
  exact h.2

end GraphRegularity.Occ
