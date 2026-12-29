prelude
import DenseMoment
namespace Sharp
open LocalGraph JointCover TraceBound
variable {n b m k H : Nat}

theorem matrix_sparse (b : Nat) (f : State n) : matrix b (-1) f = centered b f := by
  funext x y
  by_cases he : x=y
  · subst x; simp [matrix,centered,entry,key]
  · simp [matrix,he]

theorem sharp_trace (hp : 0 < b) (hb : n ≤ b*m) (hm : 0 < m) (hk : 3000 ≤ k) :
    moment n b (2*m) (-1) ≤ (samples n b).length*n*2*(2^k*m*(b*b))^m := by
  have hh := compare_trace hp hb (show 4*m+1 ≤ 5*m by omega) hm
  have hl : 0 < (samples (5*m) 3).length := by
    rw [samples,Coins.size (by decide : 0 < 3)];exact Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hl (show 0 < 5*m by omega))
  apply Nat.le_trans hh
  apply Nat.le_trans (Nat.mul_le_mul_right _ (dense_trace k hk rfl hm))
  rw [Nat.mul_pow (2^k*m),Nat.pow_mul,Nat.pow_two b]
  exact Nat.le_of_eq (by ac_rfl)

theorem sharp_markov (hp : 0 < b) (hb : n ≤ b*m) (hm : 0 < m) (hk : 3000 ≤ k)
    {j : Nat} (eq : m = 2^j) :
    Sample.count (samples n b) (fun f => ¬Bound (centered b f) H)*H^m ≤
      (samples n b).length*n*2*(2^k*m*(b*b))^m := by
  apply Nat.le_trans _ (sharp_trace hp hb hm hk)
  unfold moment
  simp only [matrix_sparse]
  let T := fun f : State n => tr (TraceBound.power (centered b f) (2*m))
  have hp : 0 ≤ Z (samples n b) T := nn (fun _ _ => positive (center_sym _ _) m)
  rw [← Int.ofNat_le, Int.natAbs_of_nonneg hp,Sample.count,← mscale,TraceBound.cast]
  apply monoZ
  intro f _
  by_cases he : Bound (centered b f) H
  · rw [Sample.no (by exact fun h => h he),Nat.zero_mul]
    exact positive (center_sym _ _) m
  · rw [Sample.yes he,Nat.one_mul]
    exact Int.le_of_not_gt (fun hh => he (tail (center_sym _ _) eq (Int.le_of_lt hh)))
end Sharp
