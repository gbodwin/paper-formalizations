import Spanning.ScaleGrowth

namespace Spanning.Scales
variable {f g : ℕ → ℕ}

theorem constant (c : ℕ) : Poly (fun _ => c) :=
  ⟨c,0,0,fun _ _ => by simp⟩

theorem logarithm : Poly (fun n => Nat.clog 2 n) :=
  ⟨1,1,0,fun _ _ => by simp⟩

theorem Poly.add (a : Poly f) (b : Poly g) : Poly (fun n => f n + g n) := by
  obtain ⟨c,d,M,u⟩ := a
  obtain ⟨e,j,N,v⟩ := b
  refine ⟨c+e,d+j,M+N,fun n hn => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((u n (by omega)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))
    ((v n (by omega)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))))

theorem Poly.mul (a : Poly f) (b : Poly g) : Poly (fun n => f n * g n) := by
  obtain ⟨c,d,M,u⟩ := a
  obtain ⟨e,j,N,v⟩ := b
  refine ⟨c*e,d+j,M+N,fun n hn => ?_⟩
  rw [pow_add,mul_mul_mul_comm c e]
  exact Nat.mul_le_mul (u n (by omega)) (v n (by omega))

theorem Poly.power (a : Poly f) (r : ℕ) : Poly (fun n => (f n)^r) := by
  induction r with
  | zero => simpa using constant 1
  | succ r ih => simpa only [pow_succ] using ih.mul a

end Spanning.Scales
