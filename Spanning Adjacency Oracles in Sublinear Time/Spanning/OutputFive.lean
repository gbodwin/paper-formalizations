import Spanning.FiveCount
import Spanning.FiveArith
import Spanning.OutputThree

namespace Spanning.Color
open Finset
variable {n D C r : ℕ} {G : Graph (Vertex n)}

noncomputable def answer5 (G : Graph (Vertex n)) (D C : ℕ) (z : Choices n) :=
  let c := centers G D C z.1
  let R := build G .five c (stream z.2)
  G.filter fun e => e ∈ R.edges ∨ (c e.1 ≠ c e.2 ∧
    (c e.1,c e.2) ∉ R.dict ∧ (c e.2,c e.1) ∉ R.dict)

def outcome5 (G : Graph (Vertex n)) (D C r : ℕ) (z : Choices n) : Prop :=
  Spanner G (answer5 G D C z) 5 ∧
    D*r*(answer5 G D C z).card ≤ D*r*n+(C+1)*(426*C*Nat.clog 2 n)^2*n^2

theorem five_good (s : Simple G) (hn : 1 < n) (scale : D ≤ C*n) (b : r ≤ C*D)
    {z : Choices n} (hz : z ∈ runs G D C r)
    (ok : z.1 ∉ badCenters G D C)
    (hit : z.2 ∉ rowFailures G (between G (centers G D C z.1)) D r (samples n C r)) :
    outcome5 G D C r z := by
  classical
  obtain ⟨hc,he⟩ := mem_product.mp hz
  have hit' : RowHit (between G (centers G D C z.1)) D r z.2 :=
    Classical.byContradiction fun no => hit (mem_filter.mpr ⟨he,no⟩)
  have a := center_supply hc ok
  simp only [Fintype.card_fin] at a
  have all : Covered G (centers G D C z.1) := spoke G (range (D-100*C*Nat.clog 2 n)) z.1 
  refine ⟨regular_five all _ (stream_ok he),?_⟩
  rw [Nat.mul_assoc D r]
  exact (Nat.mul_le_mul_left D (five_count s he all a.1 hit')).trans (five_arith scale
    (Nat.clog_pos (by decide) hn) b a.2)

end Spanning.Color
