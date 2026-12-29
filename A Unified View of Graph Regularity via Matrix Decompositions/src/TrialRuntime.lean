import TrialPolynomial
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
def boundTime (n k κ d U : ℕ) := (n+k+κ+2)^d*(U+1)
theorem absorb {a c n k κ d : ℕ} (h : a+c ≤ (n+k+κ+2)^d) (U : ℕ) :
    a+c*U ≤ boundTime n k κ d U := by
  unfold boundTime
  exact (show a+c*U ≤ (a+c)*(U+1) by nlinarith).trans (Nat.mul_le_mul_right _ h)
theorem orderedPolynomial :
    ∃ d : ℕ, ∀ {α : Type} {n k κ U : ℕ} [NeZero n] {A : MatrixQ n} {τ : ℚ}
      {o : Weak.Port α} {q : OracleQ n}, port o q k κ U →
      ∀ (ha : WL.Sized k A) (ht : Bits k (τ:ℝ)),
        (ordered o).Runs (boundTime n k κ d U) (raw k κ τ A)
          (win (wd n k κ) (8*κ) τ A (fullWord q κ U ha ht).1) := by
  obtain ⟨d,h⟩ := Growth.fullG
  refine ⟨d,?_⟩
  intro α n k κ U _ A τ o q ho ha ht
  exact (orderedT ho ha ht).mono (absorb (h (n,k,κ)) U)
theorem truncatedPolynomial :
    ∃ d : ℕ, ∀ {α : Type} {n k κ U : ℕ} [NeZero n] {A : MatrixQ n} {ε : ℚ}
      {o : Weak.Port α} {q : OracleQ n}, port o q (toleranceBits n k κ) κ U →
      WL.Sized k A → Bits k (ε:ℝ) →
        (truncated o).Runs (boundTime n k κ d U) (raw k κ ε A)
          (endSeek (wd n (toleranceBits n k κ) κ) (8*κ) (n+1) (threshold A ε κ) A
            (Machine.start A ε q (order n) κ U).1) := by
  obtain ⟨d,h⟩ := Growth.fastG
  refine ⟨d,?_⟩
  intro α n k κ U _ A ε o q ho ha he
  exact (truncatedT ho ha he).mono (absorb (h (n,k,κ)) U)
open Algorithmic Algorithmic.Arithmetic Algorithmic.Quad
theorem orderedGuarantee :
    ∃ d : ℕ, ∀ {α : Type} {n k κ U : ℕ} [NeZero n] {A : MatrixQ n} {τ : ℚ}
      {o : Weak.Port α} {q : OracleQ n}, port o q k κ U →
      WL.Sized k A → Bits k (τ:ℝ) → 0 < (τ:ℝ) → 0 < κ → CutGuarantee q κ →
      ∃ r : Machine.Record n, (ordered o).Runs (boundTime n k κ d U) (raw k κ τ A)
        (win (wd n k κ) (8*κ) τ A r) ∧
        let D := Machine.output r
        Valid D ∧ RatVec D.F ∧ RatVec (D.R (pack A)) ∧
        (∀ i, 0 < D.e i) ∧ 1 ≤ D.len ∧ D.len ≤ n^2 ∧
        D.Bounded (max (τ:ℝ) (norm₁ (pack A))) ∧
        (∀ C, |rect (D.R (pack A)) C| ≤ κ * (2*(τ:ℝ))) ∧
        pack A = full D.e D.F + D.R (pack A) := by
  obtain ⟨d,h⟩ := orderedPolynomial
  refine ⟨d,?_⟩
  intro α n k κ U _ A τ o q ho ha ht hp hk hq
  exact ⟨_,h ho ha ht,(fullCorrect U ha ht hp hk hq).2⟩
end GraphRegularity.Gate.Trial
