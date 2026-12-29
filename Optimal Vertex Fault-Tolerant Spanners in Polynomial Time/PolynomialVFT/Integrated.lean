import PolynomialVFT.Directed
import PolynomialVFT.FieldDomain
noncomputable section
namespace PolynomialVFT
open Finset SimpleGraph
attribute [local instance] Classical.propDecidable
namespace Propagation

variable {V : Type} [DecidableEq V] [Fintype V] {k f U : ℕ}

theorem randomized_cost [NeZero f] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hk : 1 ≤ k) (hd : Dense G f)
    (hu : f^(k-1)*Fintype.card V^(k+1) ≤ U^k) :
    let b := incremental V
    WHP (Fintype.card V) (fun x : Batch V f (rounds V f) =>
      Result G (b.oracle.result (sample ∘ x) G w k 32) w k f sizeC) ∧
    (∑ x : Batch V f (rounds V f), b.invoice (sample ∘ x) G w k 32
      (Fintype.card V * amount f (rounds V f))) ≤
      18*(Fintype.card (Batch V f (rounds V f)) * (3*(16*98304*logs V*sizeC*
        target (Fintype.card V) G.edgeFinset.card k f U))) := by
  refine ⟨((incremental V).oracle.randomized_refinement G w hw hk hd hu).1,?_⟩
  apply le_trans _ (Nat.mul_le_mul_left 18 (lemma45 G w hw hk hd.1 hd.2 hu))
  rw [mul_sum]
  exact sum_le_sum fun x _ => ((incremental V).refinement (sample ∘ x) G w k 32 _ hk).2

theorem deterministic_cost {I R : Type} [Fintype I] [Fintype R]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (hk : 1 ≤ k)
    {D B : ℕ} {h : I → V → R} (hp : package G w k f D B h)
    (hu : f^(k-1)*Fintype.card V^(k+1) ≤ U^k) :
    let b := incremental V
    Result G (b.oracle.result (bucketSets h) G w k (10*(2+2*D))) w k f
      (2*(160*D^2*(10*(2+2*D)))*20^2) ∧
    f * b.invoice (bucketSets h) G w k (10*(2+2*D))
      ((200*D+40)*Fintype.card I*f*Fintype.card V) ≤
      18*(16*((200*D+40)*B)*(1+2*(160*D^2*(10*(2+2*D)))*20^2)*
        target (Fintype.card V) G.edgeFinset.card k f U) := by
  refine ⟨((incremental V).oracle.deterministic_refinement G w hk hp hu).1,?_⟩
  apply le_trans _ (Nat.mul_le_mul_left 18 (hp.2.2 U hu))
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left f ((incremental V).refinement _ G w k _ _ hk).2
end Propagation
end PolynomialVFT
