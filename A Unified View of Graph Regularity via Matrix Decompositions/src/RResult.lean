import RLiteral
namespace GraphRegularity.Occ.Word
open Machine Machine.WL Cost GraphRegularity.RefineRun
variable {n b κ : ℕ} [NeZero n] {A : MatrixQ n} {G : Graph (Fin n)} {q : OracleQ n}
variable {ε C : ℚ}

/-- The word implementation returns the occupied partition and the two graph
tables. The auxiliary rational log separately records the number of oracle calls. -/
theorem weakWord (U : ℕ) (h : Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ))
    (hg : RefineRun.lift A = G.adj) (hk : 0 < κ) (hq : OracleOK q κ)
    (hε : 0 < (ε:ℝ))
    (pr : ∃ d, Pseudo G.adj d (Calibration.cap ε) (C * Calibration.W G)) :
    let v := literalWord q U false h hc he
    let Y := Occ.literal (Equiv.refl _) q U A false C ε
    v.ticks ≤ literalPrice n b U ∧ v.out = payload Y ∧ Y.calls ≤ n ∧
    v.out.1.k ≤ 2^⌊1/(ε:ℝ)^2⌋₊ ∧
    Weak G Y (68 * κ * max 1 (C:ℝ) * ε * Calibration.W G) := by
  intro v Y
  have t := Occ.literal_weak (Equiv.refl _) U hg hk hq hε pr
  exact ⟨v.within,v.exactOut,t.1,by rw [v.exactOut]; exact t.2.2.1,t.2.2.2⟩

theorem strongWord (U : ℕ) (h : Sized b A) (hc : Bits b (C:ℝ)) (he : Bits b (ε:ℝ))
    (hg : RefineRun.lift A = G.adj) (hk : 0 < κ) (hq : OracleOK q κ)
    (hε : 0 < (ε:ℝ))
    (pr : ∃ d, Pseudo G.adj d (tw (Calibration.cap ε)) (C * Calibration.W G)) :
    let v := literalWord q U true h hc he
    let Y := Occ.literal (Equiv.refl _) q U A true C ε
    v.ticks ≤ literalPrice n b U ∧ v.out = payload Y ∧ Y.calls ≤ n^3 ∧
    v.out.1.k ≤ tw ⌊1/(ε:ℝ)^2⌋₊ ∧
    Strong G Y (44 * κ * max 1 (C:ℝ) * ε * Calibration.W G) := by
  intro v Y
  have t := Occ.literal_strong (Equiv.refl _) U hg hk hq hε pr
  exact ⟨v.within,v.exactOut,t.1,by rw [v.exactOut]; exact t.2.2.1,t.2.2.2⟩

end GraphRegularity.Occ.Word
