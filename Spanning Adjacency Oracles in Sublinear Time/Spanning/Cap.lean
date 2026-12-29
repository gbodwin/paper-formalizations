import Spanning.CenterWeight

namespace Spanning.Color
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]

theorem center_tail {D s K : ℕ} (dp : 0 < D) (sp : 0 < s)
    (budget : 4*Fintype.card V*s ≤ K*D) (j : ℕ) :
    2^j * (many V (range D) (range (D-s)) (K+j)).card ≤ (words V (range D)).card := by
  let m := min s D
  have eq : (range D \ range (D-s)).card = m := by
    rw [card_sdiff_of_subset (range_mono (Nat.sub_le _ _)),card_range,card_range]
    unfold m
    omega
  have b := count_markov (V := V) (range D) (range (D-s)) (K+j)
  rw [eq,card_range,pow_add,Nat.mul_assoc] at b
  have small : m ≤ D := min_le_right .. 
  have positive : 0 < m := lt_min sp dp
  have enough : 4*Fintype.card V*m ≤ K*D :=
    (Nat.mul_le_mul_left _ (min_le_left ..)).trans budget
  have h := b.trans (moment_bound dp positive small enough)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := K) (by decide : 0 < 2))
  simpa [words] using h

def limit (n s D : ℕ) := 4*n*s/D + 1

theorem enough_limit (n s : ℕ) {D : ℕ} (dp : 0 < D) : 4*n*s ≤ limit n s D * D :=
  ((Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self _)).le

theorem limit_le (n s D : ℕ) : limit n s D * D ≤ 4*n*s + D := by
  rw [limit,Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _

end Spanning.Color
