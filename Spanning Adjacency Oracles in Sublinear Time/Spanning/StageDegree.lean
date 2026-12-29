import Spanning.StageMain

namespace Spanning.Stage
open Multi Scan Color
variable {n l j x b c δ : ℕ} {G : Graph (Vertex n)}

def degreeScan (n j b : ℕ) :=
  (Nat.clog 2 n+1)*(16*j*(n*b)+4*j*n)+n*b

theorem degree_scan (lp : 0 < l) (ok : timely G l j x)
    (cap : volume G ≤ n*b^2 ∨ volume G ≤ l*(n*b)) :
    x ≤ degreeScan n j b := by
  unfold timely at ok
  split at ok
  · rename_i small
    have vl : volume G ≤ l*(n*b) := by
      rcases cap with lim|lim
      · rcases le_total l b with h|h
        · rw [pow_two] at small
          exact small.trans ((Nat.mul_le_mul_left n (Nat.mul_le_mul_left l h)).trans_eq (by ring))
        · rw [pow_two] at lim
          exact lim.trans ((Nat.mul_le_mul_left n (Nat.mul_le_mul_right b h)).trans_eq (by ring))
      · exact lim
    apply le_trans _ (Nat.le_add_right _ (n*b))
    apply Nat.le_of_mul_le_mul_left _ lp
    exact ok.trans ((Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ vl) _)).trans_eq (by ring))
  · rename_i large
    have h : l ≤ b := by
      by_contra! a
      apply large
      rcases cap with m|m
      · exact m.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a.le _))
      · exact m.trans ((Nat.mul_le_mul_left l (Nat.mul_le_mul_left n a.le)).trans_eq (by ring))
    exact ok.trans ((Nat.mul_le_mul_left n h).trans (Nat.le_add_left _ _))

/-- Printed p. 23, degree remark after Corollary 5.8. The two
sufficient regimes use powers of the cube-root cutoff. -/
def Regime (G : Graph (Vertex n)) (δ c : ℕ) :=
  volume G ≤ n*(c*base .five n)^2 ∨ base .five n^2 ≤ c*δ

theorem regime_cap (hn : 2 ≤ n) (scale : δ ≤ 2*l) (h : Regime G δ c) :
    volume G ≤ n*(2*c*base .five n)^2 ∨ volume G ≤ l*(n*(2*c*base .five n)) := by
  let b := base .five n
  rcases h with a|a
  · exact Or.inl (a.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)))
  · have e : n ≤ b^3 := (base_spec .five hn).2.2
    have v : b^2 ≤ c*(2*l) := a.trans (Nat.mul_le_mul_left _ scale)
    rw [pow_succ] at e
    exact Or.inr ((volume_cap G).trans ((Nat.mul_le_mul_left n
      (e.trans (Nat.mul_le_mul_right _ v))).trans_eq (by unfold b; ring)))

end Spanning.Stage
