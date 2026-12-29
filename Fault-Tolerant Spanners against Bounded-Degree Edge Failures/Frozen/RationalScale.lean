prelude
import DoubleRoute
namespace PairLaw
open Sharp LocalGraph JointCover TraceBound
variable {n N b u P Q T k : Nat}

theorem calibrate (s : Span b P Q) (hn : n ≤ N) (hk : 3000 ≤ k)
    (hd : 36*Q*floorDeg k N ≤ n*P) :
    ∃ u, Regime n N b u (height u) (8*(N.log2+1)+2) (speed u) k ∧
      16*u*Q ≤ n*P ∧ n*P ≤ 40*u*Q ∧ 64*u ≤ speed u ^ 8 := by
  let u := n/(18*b)
  have hp := s.bp
  have hl : floorDeg k N ≤ u := by
    apply (Nat.le_div_iff_mul_le (show 0 < 18*b by omega)).mpr
    apply Nat.le_of_mul_le_mul_right _ s.p
    apply Nat.le_trans _ hd
    have hh := Nat.mul_le_mul_left (floorDeg k N*18) s.hi
    apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh _)
    rw [show 36=18*2 by decide];exact Nat.le_of_eq (by ac_rfl)
  have hu : 9 ≤ u := by
    have he := Nat.le_trans (Nat.le_max_left _ _) hl
    unfold floorDeg at he;omega
  have h₀ := Nat.mul_le_mul_left b hu
  have h₁ : u*(18*b) ≤ n := Nat.div_mul_le_self n _
  have h₂ : n < 18*b*(u+1) := Nat.lt_mul_div_succ n (by omega)
  rw [Nat.mul_comm u,Nat.mul_assoc] at h₁
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at h₂
  have lo : 16*b*u+1 ≤ n := by rw [Nat.mul_assoc];omega
  have hi : n ≤ 20*b*u := by rw [Nat.mul_assoc];omega
  refine ⟨u,window hn hk hl hp s.even lo hi,?_,?_,(root hl).2.2⟩
  · apply Nat.le_trans (Nat.mul_le_mul_left _ s.lo)
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul_right _ (Nat.le_of_lt lo))
  · apply Nat.le_trans (Nat.mul_le_mul_right _ hi)
    rw [show 40=20*2 by decide]
    apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
      (Nat.mul_le_mul_left (20*u) s.hi) (Nat.le_of_eq (by ac_rfl)))

theorem steps (s : Span b P Q) (hn : 2 ≤ n) (h : n*Q^T ≤ (n*P)^T)
    (hd : n*P ≤ 40*u*Q) (hq : 64*u ≤ speed u^8) :
    2*n^4 ≤ speed u^(40*T) := by
  apply time hn hq
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=T) (Nat.lt_of_lt_of_le s.p s.q))
  rw [← Nat.mul_pow]
  exact Nat.le_trans h (Nat.pow_le_pow_left (Nat.le_trans hd
    (Nat.mul_le_mul_right _ (by omega))) _)
end PairLaw
