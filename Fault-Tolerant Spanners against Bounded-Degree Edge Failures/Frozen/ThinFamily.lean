prelude
import SparseCalls
namespace TraceBound
open LocalGraph

theorem fit {i : Nat} (hi : 64 ≤ i) :
    52*threshold (2^(8*i)) ≤ 2^i := by
  have h : (2^(8*i)).log2 ≤ 8*i := by
    apply Nat.le_of_lt_succ
    apply (Nat.log2_lt (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)))).mpr
    rw [Nat.pow_succ]; have := Nat.pow_pos (n := 8*i) (by decide : 0 < 2); omega
  have hm := (order_bounds (2^(8*i))).2
  unfold threshold
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show 20*(1+2*order (2^(8*i))) ≤ 8192*i by omega) _))
  have aux : 52*(8192*i)^2 ≤ 2^i := by
    clear h hm
    induction hi with
    | refl => decide
    | @step j hj ih =>
      have hh : (j+1)*(j+1) ≤ j*j*2 := by
        have ht := Nat.mul_le_mul_left j hj
        have hp : 64 ≤ j := hj
        rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one];omega
      rw [Nat.mul_pow,Nat.pow_two (j+1),Nat.pow_succ]
      rw [Nat.mul_pow,Nat.pow_two j] at ih
      apply Nat.le_trans (Nat.mul_le_mul_left 52 (Nat.mul_le_mul_left _ hh))
      rw [← Nat.mul_assoc,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by rw [Nat.mul_assoc];exact ih)
  exact aux

theorem thin {i : Nat} (hi : 64 ≤ i) :
    let W := 2^i
    let n := W^8
    Range n n W 8 ∧ W^3 < n ∧
    (∀ b u k m, WalkMix.Range n b u k m → 41*u ≤ W → False) ∧
    (∀ b k, LocalGraph.Window n b k → width b k ≤ W → False) := by
  intro W n
  have hw : 7 ≤ W := Nat.le_trans (by decide : 7 ≤ 2^64)
    (Nat.pow_le_pow_right (by decide) hi)
  have hle : W^3 < n := by
    have h := Nat.pow_le_pow_right (by omega : 0 < W) (by decide : 4 ≤ 8)
    rw [Nat.pow_succ W 3] at h
    have : 0 < W^3 := Nat.pow_pos (by omega)
    exact Nat.lt_of_lt_of_le (by have := Nat.mul_le_mul_left (W^3) hw;omega) h
  have h₁ : W^2 ≤ W^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn : 7*W ≤ n := Nat.le_trans (Nat.mul_le_mul_right _ hw)
    (by rw [← Nat.pow_two];omega)
  refine ⟨⟨Nat.le_refl _,?_,hn,Nat.le_refl _⟩,hle,?_,?_⟩
  · unfold n W
    rw [← Nat.pow_mul,Nat.mul_comm i];exact fit hi
  · intro b u k m h hu
    have hl := Nat.le_mul_of_pos_right (4*b) (Nat.lt_of_lt_of_le h.kp h.middle)
    have hh := h.expected
    have hx := Nat.mul_le_mul_right u (show 20*b ≤ 5*(u*u) by omega)
    have hy : (41*u)^3 ≤ W^3 := Nat.pow_le_pow_left hu _
    rw [Nat.mul_pow,Nat.pow_succ u 2,Nat.pow_two u] at hy
    rw [Nat.mul_assoc 5] at hx
    have := h.high
    omega
  · intro b k h he
    have ha := Nat.le_trans (dense_needed h) (Nat.mul_le_mul he he)
    have hb := Nat.le_mul_of_pos_right (32*n) h.kp
    rw [← Nat.pow_two] at ha;omega
end TraceBound
