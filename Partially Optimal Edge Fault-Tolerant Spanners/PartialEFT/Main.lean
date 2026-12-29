import PartialEFT.Density
import Mathlib.Data.Prod.Lex

namespace PartialEFT.Graph
open scoped ENNReal
variable {V E : Type} [Fintype E] [Fintype V] {k f : ℕ}

noncomputable def key (w : E → ℝ≥0∞) (e : E) :=
  toLex (w e,Fintype.equivFin E e)

noncomputable abbrev weightOrder (w : E → ℝ≥0∞) :=
  LinearOrder.lift' (key w) (fun _ _ h =>
    (Fintype.equivFin E).injective (congrArg (fun z => (ofLex z).2) h))

theorem sorted (w : E → ℝ≥0∞) :
    letI := weightOrder w
    Monotone w := by
  intro a b h
  exact Prod.Lex.monotone_fst (key w a) (key w b) h

theorem main (G : Graph V E) (w : E → ℝ≥0∞) (D : Finset E)
    (hn : 0 < Fintype.card V) (hk : 0 < k) (hf : 0 < f) :
    letI := weightOrder w
    let H := greedy (G.test₁ w f (2*k-1)) D
    let J := greedy (G.test₂ f (2*k-1)) D
    (G.EFT w D H f (2*k-1) ∧ Size (Fintype.card V) H.card k f) ∧
    (G.EFT w D J f (2*k-1) ∧ Size (Fintype.card V) J.card k ((2*k-1)*f)) := by
  let _ := weightOrder w
  exact ⟨G.theorem14 (sorted w) hn hk hf D,G.theorem16_size (sorted w) hn hk hf D⟩

end PartialEFT.Graph
