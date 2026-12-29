import Spanning.PackedCuts
import Spanning.MatchTable
import Mathlib.Tactic.Linarith

namespace Spanning.Lower.Matching
open Finset
variable {n s : ℕ} {V : Type} [Fintype V]
    (rank : PortPair V s ↪ ℕ) (L : Bundle V s ≃ Vertex n) (M : Matching V s)

theorem distinct_edges :
    (univ.image ((M.packed rank).wire L)).card = Fintype.card (M.Rep rank) := by
  rw [card_image_of_injective _ ((M.packed rank).wire_injective L),card_univ]

include L in
theorem dense_for_linear {C : ℕ} (large : 72*C+1 ≤ s) :
    12*(C*n) ≤ Fintype.card (M.Rep rank) := by
  have a := Packed.bundle_count L
  have b := M.wires rank
  have c : 24*C*(2*s+1) ≤ s*s := by
    have z : 1 ≤ s := by omega
    linarith [Nat.mul_le_mul_left s large, Nat.mul_le_mul_left C z]
  have d := Nat.mul_le_mul_left (Fintype.card V) c
  rw [a]
  linarith

end Spanning.Lower.Matching
