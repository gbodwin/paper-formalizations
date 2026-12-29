import LinkTariff
namespace GraphRegularity.Gate.Trial.Handoff
open Machine Addr Cost
variable {n r w j k κ U : ℕ} {τ ε : ℚ} {A : MatrixQ n} {g : Fin n → Fin n → Bool}
open Algorithmic Algorithmic.Arithmetic Calibrated
namespace Transport
theorem complete (u : ℕ) :
    ∃ d f₀ : ℕ, ∀ {α : Type} {n k κ U a s : ℕ} [NeZero n] {q : OracleQ n} {o : Weak.Port α}
      {ε : ℚ} {C : ℝ} (g : Fin n → Fin n → Bool),
      port o q (toleranceBits n k κ) κ U → U ≤ fee u n (scale n k κ) → Bits k (ε:ℝ) →
      (∀ M : Mat (Fin n), Quad.VectorEstimate M) → 0 < κ → CutGuarantee q κ →
      (∀ i, g i i=false) → 0 < m (pack (graphQ g)) →
      0 < (ε:ℝ) → (ε:ℝ) ≤ 1 → 0 < a → 2*C*(4*κ+1) ≤ a →
      9*(a:ℝ)^2 / (ε:ℝ)^2 ≤ s → paper (pack (graphQ g)) s C →
      ∃ f : Ratio.Solver (Fin n), Ratio.schemes (pack (graphQ g)) ε (ε*m (pack (graphQ g))/2) f ∧
        ∀ i j : Bool, (program (buffered o) i j).Runs
          ((n+k+κ+2)^f₀ + 2^((Fast.exponent (Fast.factor κ a) ⌈2/(ε:ℝ)⌉₊ + 1)*d)) (raw k κ ε (graphQ g))
          (Key.Finish.graph g,true,Gate.mask (Key.vs n) (f (if i then bis (Fin n) else free) j)) := by
  obtain ⟨d,h⟩ := schemes
  obtain ⟨f₀,v⟩ := polynomial u d
  refine ⟨d,f₀,?_⟩
  intro α n k κ U a s _ q o ε C g ho hf hb vec hk hq hz hm he hu pa hc hs pr
  obtain ⟨f,z,t⟩ := h g (routed ho) hb vec hk hq hz hm he hu pa hc hs pr
  exact ⟨f,z,fun i j => (t i j).mono (v n k κ _ U hf)⟩
end Transport
end GraphRegularity.Gate.Trial.Handoff
