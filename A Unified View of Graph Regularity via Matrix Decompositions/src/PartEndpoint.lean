import PartTime
namespace GraphRegularity.Gate.Trial.Partition
open Machine Addr Cost
variable {n b U κ k : ℕ} {A : MatrixQ n} {C ε : ℚ}
variable {α : Type} {o : Weak.Port α} {q : OracleQ n}
open Handoff.Transport (buffered)
open RefineRun
variable {G : Graph (Fin n)}
theorem weakBound (u : ℕ) :
    ∃ d : ℕ, ∀ {α : Type} {n b U κ : ℕ} [NeZero n] {A : MatrixQ n} {C ε : ℚ}
      {G : Graph (Fin n)} {o : Weak.Port α} {q : OracleQ n},
      Weak.Interface o q (Calib.bits n b) U → U ≤ allowance u n b →
      WL.Sized b A → Bits b (C:ℝ) → Bits b (ε:ℝ) → RefineRun.lift A = G.adj →
      0 < κ → CutGuarantee q κ → 0 < (ε:ℝ) →
      (∃ v, Pseudo G.adj v (Calibration.cap ε) (C * Calibration.W G)) →
      let Y := Occ.literal (Equiv.refl _) q (charge n b U) A false C ε
      (∃ y, (weak (buffered o)).Runs ((n+b+2)^d) (source b A C ε) y ∧
        produced (Calib.width n b) Y y) ∧ Y.calls ≤ n ∧
    Y.partition.k ≤ 2^⌊1/(ε:ℝ)^2⌋₊ ∧
    Occ.Weak G Y (68 * κ * max 1 (C:ℝ) * ε * Calibration.W G) := by
  obtain ⟨d,v⟩ := polynomial u
  refine ⟨d,?_⟩
  intro α n b U κ inst A C ε G o q ho hu ha hc he hg hk hq pos pr Y
  obtain ⟨y,h,p⟩ := weakT (exchange ho) ha hc he
  obtain ⟨calls,_,g⟩ := Occ.literal_weak (Equiv.refl _) (charge n b U) hg hk hq pos pr
  exact ⟨⟨y,h.mono (v n b U hu).1,p⟩,calls,g⟩
theorem strongBound (u : ℕ) :
    ∃ d : ℕ, ∀ {α : Type} {n b U κ : ℕ} [NeZero n] {A : MatrixQ n} {C ε : ℚ}
      {G : Graph (Fin n)} {o : Weak.Port α} {q : OracleQ n},
      Weak.Interface o q (Calib.bits n b) U → U ≤ allowance u n b →
      WL.Sized b A → Bits b (C:ℝ) → Bits b (ε:ℝ) → RefineRun.lift A = G.adj →
      0 < κ → CutGuarantee q κ → 0 < (ε:ℝ) →
      (∃ v, Pseudo G.adj v (tw (Calibration.cap ε)) (C * Calibration.W G)) →
      let Y := Occ.literal (Equiv.refl _) q (charge n b U) A true C ε
      (∃ y, (strong (buffered o)).Runs ((n+b+2)^d) (source b A C ε) y ∧
        produced (Calib.width n b) Y y) ∧ Y.calls ≤ n^3 ∧
    Y.partition.k ≤ tw ⌊1/(ε:ℝ)^2⌋₊ ∧
    Occ.Strong G Y (44 * κ * max 1 (C:ℝ) * ε * Calibration.W G) := by
  obtain ⟨d,v⟩ := polynomial u
  refine ⟨d,?_⟩
  intro α n b U κ inst A C ε G o q ho hu ha hc he hg hk hq pos pr Y
  obtain ⟨y,h,p⟩ := strongT (exchange ho) ha hc he
  obtain ⟨calls,_,g⟩ := Occ.literal_strong (Equiv.refl _) (charge n b U) hg hk hq pos pr
  exact ⟨⟨y,h.mono (v n b U hu).2,p⟩,calls,g⟩

end GraphRegularity.Gate.Trial.Partition
