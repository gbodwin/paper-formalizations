import Spanning.StageAxis
import Spanning.Optimize

namespace Spanning.Stage
open Multi Color Scan Finset
variable {n l j x : ℕ} {G : Graph (Vertex n)}

theorem base_le_square (hn : 2 ≤ n) (m : Mode) : base m n ≤ base .three n := by
  have p := base_spec .three hn
  exact Nat.find_min' (exists_root m n) (p.2.2.trans
    (Nat.pow_le_pow_right p.1 (show degreePower .three ≤ degreePower m by cases m <;> decide)))

theorem volume_cap (G : Graph (Vertex n)) : volume G ≤ n*n := by
  unfold volume
  apply le_trans (sum_le_sum (g := fun _ => n) ?_)
  · simp [Vertex]
  intro v _
  exact (card_le_univ (nb G v)).trans_eq (Fintype.card_fin _)

def worstScan (n j : ℕ) := (Nat.clog 2 n+1)*(16*j*(n*base .three n)+4*j*n)+n*base .three n

theorem worst_scan (hn : 2 ≤ n) (lp : 0 < l) (ok : timely G l j x) :
    x ≤ worstScan n j := by
  let b := base .three n
  have sq : n ≤ b*b := (base_spec .three hn).2.2.trans_eq (pow_two b)
  unfold timely at ok
  split at ok
  · rename_i small
    have vl : volume G ≤ l*(n*b) := by
      rcases le_total l b with h|h
      · rw [pow_two] at small
        exact small.trans ((Nat.mul_le_mul_left n (Nat.mul_le_mul_left l h)).trans_eq (by ring))
      · exact (volume_cap _).trans ((Nat.mul_le_mul_left n (sq.trans
          (Nat.mul_le_mul_right b h))).trans_eq (by ring))
    apply le_trans _ (Nat.le_add_right _ (n*b))
    apply Nat.le_of_mul_le_mul_left _ lp
    exact ok.trans ((Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ vl) _)).trans_eq (by unfold b; ring))
  · rename_i large
    have h : l ≤ b := by
      by_contra! h
      have e := Nat.mul_le_mul_left n (sq.trans (Nat.mul_le_mul h.le h.le))
      rw [pow_two] at large
      exact large ((volume_cap _).trans e)
    exact ok.trans ((Nat.mul_le_mul_left n h).trans (Nat.le_add_left _ _))

end Spanning.Stage
