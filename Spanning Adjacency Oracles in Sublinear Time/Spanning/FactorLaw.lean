import Spanning.Neighbor

namespace Spanning.Random
open Finset Sampling
variable {n b L i : ℕ} {I : Input n} {s : State (Vertex n)}
    {a : Index (Vertex n)}

theorem disintegrate (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    (hi : i ∈ indices (vertices s b) I.degree)
    {x : Vertex n} (hx : x ∈ groups (vertices s b) I.degree i)
    {e : Edge n} (he : e ∈ State.pool I.graph s b) (y : ℚ) :
    oneSlot (a i) (2^(i+1)) I.degree x * (if x = e.1 ∨ x = e.2 then y/I.degree x else 0) =
      accepted a (vertices s b) I.degree i * (via I s b L a e x / groupProb a L i) * y := by
  have gp := (bin_pos ok large hi).ne'
  have ap : accepted a (vertices s b) I.degree i ≠ 0 := by
    rw [ok.accept_eq]
    exact (lt_of_lt_of_le (by norm_num : (0:ℚ)<1/2) (band_of_index hi).accept.1).ne'
  rw [via]
  rw [(mem_filter.mp hx).2]
  split
  · rename_i h
    rw [positions_card (mem_filter.mp he).1 h,Nat.cast_one]
    have dp : (I.degree x : ℚ) ≠ 0 := by exact_mod_cast (mem_group.mp hx).2.1
    field_simp
  · simp

theorem weighted_row (ok : Ok a (vertices s b) I.degree) (large : n ≤ 2^L)
    (live : (State.pool I.graph s b).Nonempty) (hi : i ∈ indices (vertices s b) I.degree)
    (f : Edge n → ℚ) :
    let lot := actual ok large live
    (∑ x ∈ groups (vertices s b) I.degree i, oneSlot (a i) (2^(i+1)) I.degree x *
       mean (I.degree x) (fun z => f (readEdge I x z))) =
      lot.accept i * ∑ e ∈ lot.edges, lot.propose i e * f e := by
  intro lot
  change _ = accepted a (vertices s b) I.degree i *
    ∑ e ∈ State.pool I.graph s b, rowMass I s b L a i e / groupProb a L i * f e
  simp only [rowMass,← sum_rat_div,sum_mul,mul_sum]
  rw [sum_comm (s := State.pool I.graph s b)]
  apply sum_congr rfl
  intro x hx
  rw [adjacency_sum I (mem_group.mp hx).1,mul_sum]
  exact sum_congr rfl (fun e he => (disintegrate ok large hi hx he (f e)).trans (mul_assoc ..))

end Spanning.Random
