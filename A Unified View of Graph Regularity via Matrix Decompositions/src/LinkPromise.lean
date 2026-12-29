import LinkLimited
import UniformRun
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
open Algorithmic Algorithmic.Arithmetic Calibrated
variable {q : OracleQ n} {a s : ℕ} {C : ℝ}
theorem promise [NeZero n] (g : Fin n → Fin n → Bool) (U : ℕ)
    (vec : ∀ M : Mat (Fin n), Quad.VectorEstimate M)
    (hk : 0 < κ) (hQ : CutGuarantee q κ)
    (hm : 0 < m (pack (graphQ g)))
    (he : 0 < (ε:ℝ)) (hu : (ε:ℝ) ≤ 1) (pa : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (hs : 9*(a:ℝ)^2 / (ε:ℝ)^2 ≤ s) (pr : paper (pack (graphQ g)) s C) :
    Limited (Fast.exponent (Fast.factor κ a) ⌈2/(ε:ℝ)⌉₊) (chosen g ε q κ U) := by
  obtain ⟨Q,hq,good⟩ := promote hk hQ
  have hl := explicitComplete n
  have f := fast_fit_basis (graphQ g) (threshold (graphQ g) ε κ) κ U hq hl
  rw [threshold_eq] at f
  exact limited (length g ε q κ U) f (Rule.cap (basisRule hl) vec hk good hm he pa hc
    (Nat.le_ceil _) (Fast.enough he hu hs) ((prefix_iff _ s C).mp pr))
end GraphRegularity.Gate.Trial.Handoff
