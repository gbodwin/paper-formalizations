import TrialSize
import DPTimeEndpoints
noncomputable section
open scoped Classical
open Finset
namespace GraphRegularity.DPTime
open Algorithmic Algorithmic.Fast Algorithmic.Quad GraphRegularity.Cost
variable {V : Type} [Fintype V] [Nonempty V]
variable {A : Mat V} {τ : ℝ} {Q : Mat V → Cut V} {κ : ℕ}

def vertexBits (n : ℕ) := weightSize n (Algorithmic.trials n)

theorem trial_weight (r t : ℕ) (ht : t < Algorithmic.trials (Fintype.card V)) (i : V) :
    Bits (vertexBits (Fintype.card V))
      (weights (state A τ Q (certificate Q κ) r t) i) := by
  have m := Nat.mul_le_mul_right (Fintype.card V) ht.le
  have g := Nat.mul_le_mul_left (Fintype.card V) (Nat.add_le_add_right m 1)
  exact (weighted Q κ r t i).mono (by unfold vertexBits weightSize playSize; omega)

theorem initial_weights {D : Output V} (h : initial A τ Q κ = some D) (i : V) :
    Bits (vertexBits (Fintype.card V)) (D.e i) := by
  unfold initial at h
  dsimp only at h
  split at h
  · rename_i hs
    have hr := (mem_filter.mp ((shortLengths A τ Q κ).min'_mem hs)).2
    have ht := mem_range.mp (mem_filter.mp (Finset.min'_mem _ hr)).1
    cases Option.some.inj h
    exact trial_weight _ _ ht i
  · contradiction

end GraphRegularity.DPTime
