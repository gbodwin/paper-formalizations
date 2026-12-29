import Spanning.LevelBudget

namespace Spanning.Levels
variable {n A B : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {ρ : K}

def ratioCount (A B j d : ℕ) := (2*d*j*B+A-1)/A

theorem div_ceil_le {x t : ℕ} (pos : 0 < A) :
    (x+A-1)/A ≤ t ↔ x ≤ A*t := by
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,mul_comm t]
  omega

theorem ratio_count (bp : 0 < B) (ba : B ≤ A) (r : ρ = (A:K)/B) (j d : ℕ) :
    ratioCount A B j d = ⌈(2*d*j : K)/ρ⌉₊ := by
  have pos : (0:K) < A := by exact_mod_cast (bp.trans_le ba)
  apply eq_of_forall_ge_iff
  intro t
  rw [ratioCount,div_ceil_le (bp.trans_le ba),
    Nat.ceil_le,r,div_div_eq_mul_div,div_le_iff₀ pos,mul_comm (t:K)]
  norm_cast

theorem ratio_amount (I : Input n) (bp : 0 < B) (ba : B ≤ A)
    (r : ρ = (A:K)/B) (j : ℕ) :
    (fun v => ratioCount A B j (I.degree v)) = amount I ρ j := by
  funext v
  exact ratio_count bp ba r j _

theorem ratio_bound (I : Input n) (ba : B ≤ A) (v : Vertex n) :
    let j := Nat.clog 2 n*100
    2*I.degree v*j*B+A ≤ (200*n*n+1)*A := by
  intro j
  have a : Nat.clog 2 n ≤ n := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    Nat.lt_two_pow_self.le
  have b : 2*I.degree v*j ≤ 200*n*n := by
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (I.degree_small v).le)
      (Nat.mul_le_mul_right 100 a))
    exact le_of_eq (by ring)
  rw [Nat.add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul b ba) _

end Spanning.Levels
