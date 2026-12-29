import TrialFull
namespace GraphRegularity.Gate.Trial
open Machine Addr Cost LearnRun
variable {α : Type} {n κ k r U s : ℕ} {A : MatrixQ n} {q : OracleQ n} {o : Weak.Port α}
variable {x : DistQ n} {τ : ℚ}
open Algorithmic Algorithmic.Arithmetic Algorithmic.Quad
theorem direct [NeZero n] (ho : port o q k κ U) (ha : WL.Sized k A) (ht : Bits k (τ:ℝ))
    (hp : 0 < (τ:ℝ)) (hk : 0 < κ) (hq : CutGuarantee q κ) :
    let w := wd n k κ
    let j := 8*κ
    ∃ r : Machine.Record n, (program o).Runs (time n k κ U) (base w j τ A) (win w j τ A r) ∧
      let D := Machine.output r
      Valid D ∧ RatVec D.F ∧ RatVec (D.R (pack A)) ∧
      (∀ i, 0 < D.e i) ∧ 1 ≤ D.len ∧ D.len ≤ n^2 ∧
      D.Bounded (max (τ:ℝ) (norm₁ (pack A))) ∧
      (∀ C, |rect (D.R (pack A)) C| ≤ κ * (2*(τ:ℝ))) ∧
      pack A = full D.e D.F + D.R (pack A) := by
  intro w j
  exact ⟨_,programT ho ha ht,(fullCorrect U ha ht hp hk hq).2⟩
theorem short [NeZero n] (ho : port o q k κ U) (ha : WL.Sized k A) (ht : Bits k (τ:ℝ))
    (hp : 0 < (τ:ℝ)) (hk : 0 < κ) (hq : CutGuarantee q κ)
    (vec : ∀ M : Mat (Fin n), VectorEstimate M)
    {d : Fin n → ℝ} {s : ℕ} {B : ℝ} (hs : 0 < s) (pr : Pseudo (pack A) d s B)
    (hb : B ≤ Real.sqrt s * τ / 2) :
    let w := wd n k κ
    let j := 8*κ
    ∃ r : Machine.Record n, (program o).Runs (time n k κ U) (base w j τ A) (win w j τ A r) ∧
      r.len ≤ 4*(L κ)^2*s := by
  intro w j
  exact ⟨_,programT ho ha ht,fullShort U ha ht hp hk hq vec hs pr hb⟩
end GraphRegularity.Gate.Trial
