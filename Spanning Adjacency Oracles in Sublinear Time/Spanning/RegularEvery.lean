import Spanning.RegularRead

namespace Spanning.Regular
open Finset Color
variable {K : Type} [Field K] [LinearOrder K] [FloorSemiring K]
  {n : ℕ} {D C : K} {z : Choices n} {r : ℕ}

theorem claim_4_2_all (I : Input n) (h : z ∈ runs I.graph ⌈D⌉₊ ⌈C⌉₊ r) :
    Decodes .three I (prepare3 I.graph D C z) (result3 I.graph D C z) ∧
      Spanner I.graph (result3 I.graph D C z) 3 := by
  refine ⟨decode_three ..,?_⟩
  unfold result3
  split
  · exact spanner_of_edges Subset.rfl (fun _ g => (Short.edge g).relax (by decide))
  have a : Covered I.graph (Color.centers I.graph ⌈D⌉₊ ⌈C⌉₊ z.1) := spoke I.graph _ _
  exact regular_three a _ (stream_ok (mem_product.mp h).2)

theorem lemma_5_1_all (I : Input n) (h : z ∈ runs I.graph ⌈D⌉₊ ⌈C⌉₊ r) :
    Decodes .five I (prepare5 I.graph D C z) (result5 I.graph D C z) ∧
      Spanner I.graph (result5 I.graph D C z) 5 := by
  refine ⟨decode_five ..,?_⟩
  unfold result5
  split
  · exact spanner_of_edges Subset.rfl (fun _ g => (Short.edge g).relax (by decide))
  have a : Covered I.graph (Color.centers I.graph ⌈D⌉₊ ⌈C⌉₊ z.1) := spoke I.graph _ _
  exact regular_five a _ (stream_ok (mem_product.mp h).2)

end Spanning.Regular
