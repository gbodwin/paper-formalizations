import Spanning.Amplify
import Spanning.ShuffleBatch

namespace Spanning.Out
open Finset
variable {n d C c M : ℕ}

abbrev Choice (n : ℕ) := Vertex n → Finset (Vertex n)

/-- Incident edges are included if either endpoint picked the other.
Each row of pool G d is a uniform min(degree,d)-subset. -/
def unionRows (x : Choice n) : Graph (Vertex n) :=
  univ.biUnion fun v => (x v).image (key v)

theorem rows_subset (I : Input n) {x : Choice n} (m : x ∈ pool I.graph d) :
    unionRows x ⊆ I.graph := by
  intro e h
  obtain ⟨v,_,a⟩ := mem_biUnion.mp h
  obtain ⟨w,hw,rfl⟩ := mem_image.mp a
  have u := (mem_powersetCard.mp (Fintype.mem_piFinset.mp m v)).1 hw
  rw [Scan.rows_match] at u
  exact (I.exactList v w).mp (List.mem_toFinset.mp u)

noncomputable def total (I : Input n) (d : ℕ) :=
  ∑ x ∈ pool I.graph d, (crossing I.graph (unionRows x)).card

/-- External citation [11], Theorem 2.6 of the pinned paper.
The constants absorb the logarithm base and finite-size exceptions.
No proof of this proposition is imported. -/
def Holm (c C : ℕ) :=
  ∀ (n : ℕ) (I : Input n) (d : ℕ), 2 ≤ n → 0 < d → c*Nat.clog 2 n ≤ d →
    d*total I d ≤ (pool I.graph d).card*(C*n)

def Citation26 := ∃ c C, 0 < c ∧ 0 < C ∧ Holm c C

theorem markov_input (source : Holm c C) (I : Input n) (hn : 2 ≤ n)
    (dp : 0 < d) (cut : c*Nat.clog 2 n ≤ d) (enough : 2*C*n ≤ d*(M+1)) :
    2*total I d ≤ (pool I.graph d).card*(M+1) := by
  apply Nat.le_of_mul_le_mul_left _ dp
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left 2 (source n I d hn dp cut)).trans
  rw [mul_left_comm 2,← mul_assoc 2,mul_left_comm d]
  exact Nat.mul_le_mul_left _ enough

open Classical in
theorem k_out_tail (source : Holm c C) (I : Input n) (hn : 2 ≤ n) (r : ℕ)
    (dp : 0 < d) (cut : c*Nat.clog 2 n ≤ d) (enough : 2*C*n ≤ d*(M+1)) :
    let E := tapes (pool I.graph d) r
    2^r*(E.filter fun w => M < (crossing I.graph (combined unionRows w)).card).card ≤
      E.card :=
  amplified I.graph (pool I.graph d) unionRows M r (markov_input source I hn dp cut enough)

end Spanning.Out
