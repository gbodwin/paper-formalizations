import LinkTotal
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
open Algorithmic
def bound (n k κ e d U : ℕ) :=
  (2*(n+k+κ+2))^d + 2^((e+1)*d) + fastCalls n * U
theorem separate (n k κ e d U : ℕ) : limit n k κ e d U ≤ bound n k κ e d U := by
  unfold limit bound
  apply Nat.add_le_add_right
  rcases le_total (2^e) (n+k+κ+2) with h|h
  · exact (Nat.pow_le_pow_left (by omega : n+k+κ+2^e+2 ≤ 2*(n+k+κ+2)) d).trans (Nat.le_add_right _ _)
  · rw [pow_mul,pow_succ]
    exact (Nat.pow_le_pow_left (by omega : n+k+κ+2^e+2 ≤ 2^e*2) d).trans (Nat.le_add_left _ _)
theorem runtime :
    ∃ d : ℕ, ∀ {α : Type} {n k κ e U : ℕ} [NeZero n] {q : OracleQ n} {o : Weak.Port α} {ε : ℚ}
      (g : Fin n → Fin n → Bool), port o q (toleranceBits n k κ) κ U → Bits k (ε:ℝ) →
      Limited e (chosen g ε q κ U) → ∀ m b : Bool,
      (program o m b).Runs (bound n k κ e d U) (raw k κ ε (graphQ g))
        (answer m g (Machine.select (graphQ g) ε q (order n) κ U m b).1) := by
  obtain ⟨d,h⟩ := prices
  refine ⟨d,?_⟩
  intro α n k κ e U _ q o ε g ho he hv m b
  exact (programT ho he g m b).mono ((h k κ U _ hv).trans (separate _ _ _ _ _ _))
end GraphRegularity.Gate.Trial.Handoff
