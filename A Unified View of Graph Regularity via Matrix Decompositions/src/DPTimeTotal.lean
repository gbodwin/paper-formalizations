import DPTimeWork
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.DPTime
open Algorithmic Algorithmic.Fast Algorithmic.Quad Algorithmic.Arithmetic Calibrated

variable {V : Type} [Fintype V] [Nonempty V]
variable {A : Mat V} {ε C : ℝ} {Q : Mat V → Cut V} {κ a s : ℕ}


/-- S accounts for search and preprocessing. T is a cost per primitive
operation. The slot factor is bounded explicitly for each generated batch. -/
theorem fast_total (vec : ∀ M : Mat V, VectorEstimate M) (hk : 0 < κ)
    (hq : RationalGuarantee Q κ)
    (ha : RatVec A) (hr : ε ∈ R)
    (hn : ∀ p, 0 ≤ A p) (hz : ∀ i, A (i,i) = 0) (hm : 0 < m A)
    (he : 0 < ε) (hu : ε ≤ 1) (pa : 0 < a) (hc : 2*C*(4*κ+1) ≤ a)
    (hs : 9*(a:ℝ)^2 / ε^2 ≤ s) (pr : paper A s C) (S T : ℕ) :
    let τ := tol κ ε (m A)
    let res := evaluate A (initial A τ Q κ)
    Ratio.schemes A ε (ε*m A/2) res.1 ∧
    S + T * work (initial A τ Q κ) ≤
      bound (Fintype.card V) (Fast.factor κ a) ⌈2/ε⌉₊ 0 S (T*slot (Fintype.card V)) := by
  intro τ res
  have h := fast_costed vec hk hq ha hr hn hz hm he hu pa hc hs pr S (T*slot (Fintype.card V))
  refine ⟨h.2.1, le_trans ?_ h.2.2⟩
  have f := work_le (A := A) (Q := Q) (κ := κ) (show 0 < τ by unfold τ tol; positivity)
  unfold cost
  rw [mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left T f) S

theorem loops_total (vec : ∀ M : Mat V, VectorEstimate M) (hk : 0 < κ)
    (hq : RationalGuarantee Q κ) (bin : Loops.Binary A)
    (hr : ε ∈ R) (he : 0 < ε) (hu : ε ≤ 1) (hc : 0 ≤ C) (ha : 0 < a)
    (factorA : 2*(2*C)*(4*κ+1) ≤ a)
    (hs : max (25*(a:ℝ)^2) ((32*(2*C))^2) / ε^2 ≤ s)
    (pr : ∃ d, Pseudo A d s (C * Calibrated.weight A)) (S T : ℕ) :
    let res := evaluateLoops A Q κ ε
    Ratio.schemes A ε (ε*m A/4) res.1 ∧
    S + T * loopWork A Q κ ε ≤
      bound (Fintype.card V) (Fast.factor κ a) ⌈4/ε⌉₊ (2^⌈128*(2*C)^2⌉₊)
        S (T*slot (Fintype.card V)) := by
  intro res
  have h := loops_costed vec hk hq bin hr he hu hc ha factorA hs pr S (T*slot (Fintype.card V))
  refine ⟨h.2.1, le_trans ?_ h.2.2⟩
  have f := loopWork_le (A := A) (Q := Q) (κ := κ) he
  unfold cost
  rw [mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left T f) S

end GraphRegularity.DPTime
