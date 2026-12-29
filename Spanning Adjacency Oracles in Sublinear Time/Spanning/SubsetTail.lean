import Spanning.SubsetMoment

namespace Spanning.Scan
open Color Finset Multi
variable {n l j : ℕ} {V : Type} [Fintype V] [DecidableEq V]

def overflow (S : Finset V) (l j : ℕ) :=
  (words V (range l)).filter fun w => limit S.card (2*j) l + j ≤ (marked S (excluded l j) w).card

theorem subset_tail (S : Finset V) (lp : 0 < l) (jp : 0 < j) :
    2^j*(overflow S l j).card ≤ (words V (range l)).card := by
  let m := min (2*j) l
  let K := limit S.card (2*j) l
  have t : 2^(K+j)*(overflow S l j).card ≤
      (l+m)^S.card * l^(Fintype.card V-S.card) := by
    have c := subset_moment S (range l) (excluded l j)
    have eq : (range l \ excluded l j).card = m := by
      rw [excluded,card_sdiff_of_subset (range_mono (Nat.sub_le _ _)),card_range,card_range]
      unfold m
      omega
    rw [eq,card_range] at c
    rw [← c]
    calc
      _ = ∑ _ ∈ overflow S l j, 2^(K+j) := by simp [Nat.mul_comm]
      _ ≤ ∑ w ∈ overflow S l j, 2^(marked S (excluded l j) w).card :=
        sum_le_sum fun _ h => Nat.pow_le_pow_right (by decide) (mem_filter.mp h).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have e : 4*S.card*m ≤ K*l :=
    (Nat.mul_le_mul_left _ (min_le_left ..)).trans (enough_limit _ _ lp)
  have b := Nat.mul_le_mul_right (l^(Fintype.card V-S.card))
    (moment_bound lp (show 0 < m from lt_min (by omega) lp) (min_le_right ..) e)
  rw [Nat.mul_assoc,← pow_add,Nat.add_sub_of_le (card_le_univ S)] at b
  rw [pow_add,Nat.mul_assoc] at t
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := K) (by decide : 0 < 2))
  simpa [words] using t.trans b

end Spanning.Scan
