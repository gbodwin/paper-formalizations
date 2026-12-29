import PathDiscrepancy.LineTrace

namespace PathDiscrepancy.PointLine
open Finset
universe u v
variable {V : Type u} {I : Type v} [DecidableEq V] {P : Finset I} {S : Finset V}
  {row : I → Finset V} {d C : ℕ}

theorem Regular.ratio (h : Regular P S row d C) :
    S.card*traceTwo P S row ≤ 2*C*(traceOne P S row)^2 := by
  apply (Nat.mul_le_mul_left _ h.second).trans
  rw [← h.equal]
  calc
    _ = 2*C*traceOne P S row*(P.card*d) := by ring
    _ ≤ 2*C*traceOne P S row*traceOne P S row := Nat.mul_le_mul_left _ h.low
    _ = _ := by ring

def loss (C : ℕ) := C*(4608*(2*C)^2)^3

theorem rate {n T Q M : ℕ} (pos : 0 < T) (size : n ≤ C*d^3) (low : n*d ≤ T)
    (ratio : n*Q ≤ 2*C*T^2) (mass : T^5 ≤ 4608*(n*Q)^2*M) :
    n^4 ≤ loss C*M^3 := by
  have cap : T ≤ 4608*(2*C)^2*M := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pos (n := 4))
    calc
      T^4*T = T^5 := by ring
      _ ≤ _ := mass
      _ ≤ 4608*(2*C*T^2)^2*M := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ratio _))
      _ = _ := by ring
  calc
    _ = n^3*n := by ring
    _ ≤ n^3*(C*d^3) := Nat.mul_le_mul_left _ size
    _ = C*(n*d)^3 := by ring
    _ ≤ C*(4608*(2*C)^2*M)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (low.trans cap) _)
    _ = _ := by unfold loss; ring

theorem Regular.hereditary {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (h : Regular P S row d C) (ext : RMS.LarsenSpectral.{u,v,_} R)
    (pos : 0 < P.card) (len : 0 < d) :
    ∃ Y ⊆ S, ∀ c, P.card^4 ≤ loss C * (RMS.squares P row Y c)^3 := by
  have t := (Nat.mul_pos pos len).trans_le h.low
  obtain ⟨Y,sub,low⟩ := RMS.rms_trace ext h.inside h.equal.ge
    (pos.trans_eq h.equal) t
  refine ⟨Y,sub,fun c => rate (Q := traceTwo P S row) t h.size h.low ?_ ?_⟩
  · rw [h.equal]; exact h.ratio
  rw [h.equal]; exact low c

end PathDiscrepancy.PointLine
