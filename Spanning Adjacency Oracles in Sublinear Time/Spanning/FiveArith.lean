import Spanning.ThreeArith

namespace Spanning.Color
variable {n D C r L A : ℕ}

theorem five_arith (h : D ≤ C*n) (p : 0 < L) (b : r ≤ C*D)
    (a : A ≤ limit n (100*C*L) D + 25*L) :
    D*(r*(n+A^2)+A^2*D) ≤ D*r*n+(C+1)*(426*C*L)^2*n^2 := by
  have cap := small_centers h p a
  calc
    _ = D*r*n+D*(r*A^2+A^2*D) := by ring
    _ ≤ D*r*n+D*(C*D*A^2+A^2*D) := Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ b) _)) _
    _ = D*r*n+(C+1)*(A*D)^2 := by ring
    _ ≤ D*r*n+(C+1)*(426*n*C*L)^2 := Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _)) _
    _ = _ := by ring

end Spanning.Color
