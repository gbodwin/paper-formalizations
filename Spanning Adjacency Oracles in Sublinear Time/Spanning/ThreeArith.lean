import Spanning.Cap

namespace Spanning.Color
variable {n D C r L A : ℕ}

theorem small_centers (h : D ≤ C*n) (p : 0 < L)
    (a : A ≤ limit n (100*C*L) D + 25*L) :
    A*D ≤ 426*n*C*L := by
  calc
    _ ≤ (limit n (100*C*L) D + 25*L)*D := Nat.mul_le_mul_right _ a
    _ ≤ 4*n*(100*C*L) + D + 25*L*D := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (limit_le ..) _
    _ = 400*n*C*L + (1+25*L)*D := by ring
    _ ≤ 400*n*C*L + (26*L)*(C*n) :=
      Nat.add_le_add_left (Nat.mul_le_mul (by omega) h) _
    _ = _ := by ring

theorem combined_size (h : D ≤ C*n) (p : 0 < L) (b : r ≤ C*D)
    (a : A ≤ limit n (100*C*L) D + 25*L) :
    r*(n+n*A) + n*A*D ≤ (C*C+426*C*(C+1))*L*n^2 := by
  have cap := small_centers h p a
  calc
    _ ≤ C*D*(n+n*A) + n*A*D := Nat.add_le_add_right (Nat.mul_le_mul_right _ b) _
    _ = C*n*D + (C+1)*n*(A*D) := by ring
    _ ≤ C*n*(C*n) + (C+1)*n*(426*n*C*L) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ cap)
    _ ≤ C*n*(C*n)*L + (C+1)*n*(426*n*C*L) :=
      Nat.add_le_add_right (Nat.le_mul_of_pos_right _ p) _
    _ = _ := by ring

end Spanning.Color
