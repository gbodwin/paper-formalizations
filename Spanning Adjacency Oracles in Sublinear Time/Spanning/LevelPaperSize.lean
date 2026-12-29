import Spanning.LevelPaperUnion

namespace Spanning.Levels
open Finset
variable {n k j Z : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ρ r : K}

theorem paper_bound (I : Input n) (hr : 1 ≤ r) (e : r^(k+1) = n) (hp : 1 ≤ ρ)
    (ju : ℕ) (round : r ≤ Z) :
    (paper (selection hr) I k ρ ju).prob (failures I (quota Z ⌈ρ⌉₊ ju) ⌈ρ⌉₊) ≤
      (events n k : K)/(2:K)^ju := by
  let b := selection hr
  let μ := paper b I k ρ ju
  have h : μ.prob (fun a => quota Z ⌈ρ⌉₊ ju < (survivors (plan I a) k).card) ≤ 1/(2:K)^ju := by
    apply Law.left_bound
    intro y
    apply le_trans _ (high_count (markLaw b n k) _ (pow_pos b.pos _) (pow_le_one₀ b.pos.le b.small)
      (last_moment b I y) ((final_rate hr e).le.trans round) ju)
    apply Law.prob_mono
    intro x bad
    exact (Nat.le_add_right ..).trans_lt bad
  have z : 2*Z*(⌈ρ⌉₊+ju) ≤ quota Z ⌈ρ⌉₊ ju := Nat.le_add_left ..
  unfold failures
  apply (μ.either _ _).trans
  apply le_trans (add_le_add h ((μ.either _ _).trans
    (add_le_add (paper_marks ρ b I (selected_enough hr round) z) ((μ.either _ _).trans
      (add_le_add (paper_pools b I hp) (paper_groups b I hp))))))
  unfold events
  push_cast
  exact le_of_eq (by ring)

/-- Lemma 6.2 with k+1 total rounds, an exact positive root, and ρ≥1.
Every sample has size min(degree,ceil(200 degree clog₂(n)/ρ)). -/
theorem paper_size (I : Input n) (hn : 2 ≤ n) (le : k+1 ≤ n)
    (h : 1 ≤ r) (e : r^(k+1) = n) (hp : 1 ≤ ρ) :
    let j := Nat.clog 2 n*100
    (paper (selection h) I k ρ j).prob (fun a => ¬satisfies I r ρ j a) ≤
      1/(n:K)^95 := by
  intro j
  apply le_trans _ ((paper_bound I h e hp j (Nat.le_ceil r)).trans (round_error hn le))
  apply Law.prob_mono
  intro a bad
  by_contra clean
  apply bad
  have q := conditional_size (regular_of_clean I a clean)
    (Nat.ceil_pos.mpr (zero_lt_one.trans_le hp))
  refine ⟨q.1,?_⟩
  apply (Nat.cast_le.mpr q.2).trans
  change ((n * (k+1 + quota ⌈r⌉₊ ⌈ρ⌉₊ j * ⌈ρ⌉₊) : ℕ) : K) ≤ _
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add k,Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (scaled h hp j) _) (Nat.cast_nonneg _)

end Spanning.Levels
