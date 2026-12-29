import PartCap
namespace GraphRegularity.Gate.Trial.Partition.Looped
open Machine Addr Cost Handoff
variable {n k U κ : ℕ} {ε : ℚ} {g : Fin n → Fin n → Bool}
variable {V : Type} [DecidableEq V]
open Algorithmic Algorithmic.Arithmetic Calibrated
open Handoff.Transport (buffered fee)
def budget (n k κ D e f d w : ℕ) :=
  Box.join (overhead n) ((n+k+κ+2)^f + 2^((e+1)*d) + padBound n D w)
theorem loops (u : ℕ) :
    ∃ f d w : ℕ, ∀ {α : Type} {n k κ U a r : ℕ} [NeZero n] {q : OracleQ n} {o : Weak.Port α}
      {ε : ℚ} {C : ℝ} (g : Fin n → Fin n → Bool),
      port o q (toleranceBits n k κ) κ U → U ≤ fee u n (scale n k κ) →
      Bits k ((ε/2:ℚ):ℝ) → (∀ M : Mat (Fin n), Quad.VectorEstimate M) → 0 < κ → CutGuarantee q κ →
      Loops.Binary (pack (graphQ g)) → 0 < (ε:ℝ) → (ε:ℝ) ≤ 1 → 0 ≤ C → 0 < a →
      2*(2*C)*(4*κ+1) ≤ a → max (25*(a:ℝ)^2) ((32*(2*C))^2) / (ε:ℝ)^2 ≤ r →
      (∃ v, Pseudo (pack (graphQ g)) v r (C * Calibrated.weight (pack (graphQ g)))) →
      ∃ h : Ratio.Solver (Fin n),
        Ratio.schemes (pack (graphQ g)) ε (ε*m (Loops.off (pack (graphQ g)))/2) h ∧
        ∀ i j : Bool, ∃ z, (execute (buffered o) i j).Runs
          (budget n k κ (smallPool C) (exponent κ a ε) f d w) (data k κ ε g)
          ((Key.Finish.graph g,true,Gate.mask (Key.vs n) (h (if i then bis (Fin n) else free) j)),z) := by
  obtain ⟨d,t⟩ := Handoff.runtime
  obtain ⟨f,v⟩ := Transport.polynomial u d
  obtain ⟨w,p⟩ := duration
  refine ⟨f,d,w,?_⟩
  intro α n k κ U a r inst q o ε C g ho hu hb vec hk hq bin he hi hc ha fa hs pr
  let T := Transport.price n (scale n k κ) U
  have a₀ := alternatives g T vec hk hq bin he hi hc ha fa hs pr
  have j₀ := uniform_loops (graphQ g) ε T vec hk hq bin he hi hc ha fa hs pr
  refine ⟨_,j₀.1,?_⟩
  intro i j
  have r₀ := executeT (o:=buffered o) (k:=k) (q:=q) (U:=T) (κ:=κ) (ε:=ε) bin i j
    ((n+k+κ+2)^f + 2^((exponent κ a ε+1)*d) + padBound n (smallPool C) w)
  obtain ⟨z,h⟩ := r₀ (by
    intro yes
    rw [ite_eq_left yes] at a₀
    exact (t g (Transport.routed ho) hb a₀ i j).mono ((v n k κ _ U hu).trans (Nat.le_add_right _ _)))
    (by
      intro no
      rw [ite_eq_right (by simp [no])] at a₀
      exact (p g a₀).trans (Nat.le_add_left _ _))
  rw [(j₀.2 i j).1,validAnswer j₀.1] at h
  exact ⟨z,h⟩
end GraphRegularity.Gate.Trial.Partition.Looped
