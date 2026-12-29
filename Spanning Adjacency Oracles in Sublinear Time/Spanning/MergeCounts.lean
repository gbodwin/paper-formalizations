import Spanning.SingleReady

namespace Spanning.Memory.Single
open Finset
variable {n b : ℕ} {I : Input n} {s : State (Vertex n)}

/-- Successful merges, allowing the bucket number to change. -/
def SuccessLog (I : Input n) : State (Vertex n) → List (ℕ × Edge n) → Prop
| _, [] => True
| s, (b,e)::es => e ∈ State.successes I.graph s b ∧ SuccessLog I (s.merge e) es

theorem root_count (v : Vertex n) {es : List (ℕ × Edge n)} (ok : SuccessLog I s es) :
    es.length+1 ≤ s.roots.card := by
  induction es generalizing s with
  | nil => exact card_pos.mpr ⟨_,s.mem_roots v⟩
  | cons p es ih =>
    rcases p with ⟨b,e⟩
    rw [SuccessLog] at ok
    rw [List.length_cons]
    exact (ih ok.2).trans_lt (State.decrease s e (mem_filter.mp ok.1).2.1)

theorem success_count {es : List (ℕ × Edge n)} (ok : SuccessLog I s es) :
    es.length ≤ n-1 := by
  by_cases h : 0 < n
  · have a := root_count ⟨0,h⟩ ok
    have b : s.roots.card ≤ n := by simpa [Vertex] using card_le_univ s.roots
    omega
  cases es with
  | nil => exact Nat.zero_le _
  | cons p _ => have := p.2.1.isLt; omega

theorem scale_count {es : List (Edge n)} (ok : Moves I b s es) :
    2^b*es.length ≤ (s.low b).card := by
  induction es generalizing s with
  | nil => simp
  | cons e es ih =>
    rw [Moves] at ok
    rw [List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add_right (ih ok.2) _).trans (State.low_drop ok.1)

theorem bucket_count {es : List (Edge n)} (ok : Moves I b s es) :
    es.length ≤ n/2^b := by
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),Nat.mul_comm]
  exact (scale_count ok).trans (by simpa [Vertex] using card_le_univ (s.low b))

end Spanning.Memory.Single
