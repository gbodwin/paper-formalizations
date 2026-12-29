import Spanning.Light
import Spanning.ThreeArith
import Spanning.GoodCenter
import Spanning.TwoStage

/-! Claim 4.3, printed p. 15. The output is defined for all random tapes. -/
namespace Spanning.Color
open Finset
variable {n D C r : ℕ} {G : Graph (Vertex n)}

abbrev Choices (n : ℕ) := (Vertex n → ℕ) × (Vertex n → Finset (Vertex n))

noncomputable def centers (G : Graph (Vertex n)) (D C : ℕ) (w : Vertex n → ℕ) :=
  label G (range (D-100*C*Nat.clog 2 n)) w

noncomputable def answer3 (G : Graph (Vertex n)) (D C : ℕ) (z : Choices n) :=
  let c := centers G D C z.1
  let R := build G .three c (stream z.2)
  G.filter fun e => e ∈ R.edges ∨ (c e.1 ≠ c e.2 ∧
    (e.1,c e.2) ∉ R.dict ∧ (e.2,c e.1) ∉ R.dict)

def samples (n C r : ℕ) := C*r*(100*Nat.clog 2 n)

def runs (G : Graph (Vertex n)) (D C r : ℕ) :=
  words (Vertex n) (range D) ×ˢ pool G (samples n C r)

theorem runs_live (G : Graph (Vertex n)) (dp : 0 < D) (C r : ℕ) :
    (runs G D C r).Nonempty :=
  (Fintype.piFinset_nonempty.mpr (fun _ => ⟨0,mem_range.mpr dp⟩)).product (pool_live ..)

def outcome (G : Graph (Vertex n)) (D C r : ℕ) (z : Choices n) : Prop :=
  Spanner G (answer3 G D C z) 3 ∧
    r*(answer3 G D C z).card ≤ (C*C+426*C*(C+1))*Nat.clog 2 n*n^2

theorem three_good (s : Simple G) (hn : 1 < n) (scale : D ≤ C*n) (b : r ≤ C*D)
    {z : Choices n} (hz : z ∈ runs G D C r)
    (ok : z.1 ∉ badCenters G D C)
    (hit : z.2 ∉ failures G (centers G D C z.1) D r (samples n C r)) :
    outcome G D C r z := by
  classical
  obtain ⟨hc,he⟩ := mem_product.mp hz
  have hit' : HeavyHit G (centers G D C z.1) D r z.2 :=
    Classical.byContradiction fun no => hit (mem_filter.mpr ⟨he,no⟩)
  have a := center_supply hc ok
  simp only [Fintype.card_fin] at a
  have all : Covered G (centers G D C z.1) := spoke G (range (D-100*C*Nat.clog 2 n)) z.1 
  refine ⟨regular_three all _ (stream_ok he),?_⟩
  exact (three_count s he all a.1 hit').trans (combined_size scale
    (Nat.clog_pos (by decide) hn) b a.2)

end Spanning.Color
