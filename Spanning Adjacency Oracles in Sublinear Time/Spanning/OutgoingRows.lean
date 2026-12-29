import Spanning.OutWidth

namespace Spanning.Out
open Finset Shuffle Levels
variable {n d : ℕ} {I : Input n}

/-- Counts list reads sent *from* v by the random k-out sampler, including
repetitions. A failed rank tape does not issue any of the sampled reads. -/
def outgoing (x : SeedFor I d) (v : Vertex n) : ℕ :=
  match (ranks I d x).val with
  | none => 0
  | some y => ∑ i, (sample I v d (y i v)).queries

theorem outgoing_exact (x : SeedFor I d) (v : Vertex n) :
    outgoing x v = if (ranks I d x).val.isSome then
      (extra n+1)*min d (I.degree v) else 0 := by
  cases e : (ranks I d x).val with
  | none => simp [outgoing,e]
  | some y =>
    obtain ⟨z,m,rfl⟩ := rank_source x e
    have a (i : Fin (extra n+1)) :
        (sample I v d (strip d z i v)).queries = min d (I.degree v) := by
      have t : z i v ∈ Shuffle.tapes I v :=
        Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp m i) v
      simp only [strip,shorten,sample_short,(sample_ok t d).2.2.1]
    simp [outgoing,e,a]

theorem outgoing_bound {ε : ℝ} (ep : 0 < ε) (es : ε ≤ 1) (c C : ℕ)
    (x : SeedFor I (request n c C ε)) (v : Vertex n) :
    (outgoing x v:ℝ) ≤ ((Nat.clog 2 n:ℝ)*94+1)*(c*Nat.clog 2 n+4*(C:ℝ))/ε := by
  have u : outgoing x v ≤ (extra n+1)*request n c C ε := by
    rw [outgoing_exact]
    split
    · exact Nat.mul_le_mul_left _ (min_le_left ..)
    · exact Nat.zero_le _
  apply (Nat.cast_le (α := ℝ) |>.mpr u).trans
  rw [le_div_iff₀ ep,Nat.cast_mul,mul_assoc]
  have b := mul_le_mul_of_nonneg_left (request_small n c C ep es)
    (Nat.cast_nonneg (α := ℝ) (extra n+1))
  simpa [extra] using b

end Spanning.Out
