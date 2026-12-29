import Mathlib.Tactic.Linarith
import Spanning.BucketSize
import Spanning.Cap

namespace Spanning.Multi
open Color
variable {δ n l j a r z : ℕ}

theorem chosen_size (jp : 0 < j) (le : l ≤ n)
    (bound : a ≤ limit n (2*j) l + j) : l*a ≤ 10*n*j := by
  have h := Nat.mul_le_mul_right l bound
  rw [Nat.add_mul] at h
  have c := limit_le n (2*j) l
  have d : l ≤ n*j := le.trans (Nat.le_mul_of_pos_right _ jp)
  have e : j*l ≤ n*j := (Nat.mul_le_mul_left j le).trans (Nat.mul_comm ..).le
  rw [Nat.mul_comm l]
  linarith

/-- Clear the denominators r and δ. Each bucket is charged by the
global minimum relevant scale up to a factor of two. -/
theorem three_scale (lo : δ ≤ 2*l)
    (card : l*a ≤ 10*n*j) (size : r*z ≤ r*(n+n*a)+n*a*l) :
    (r*δ)*z ≤ (r*δ)*n + 20*n^2*j*r + 10*n^2*j*δ := by
  have h : δ*a ≤ 20*n*j :=
    (Nat.mul_le_mul_right a lo).trans (by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left 2 card).trans (le_of_eq (by ring)))
  have b := Nat.mul_le_mul_left (n*r) h
  have c := Nat.mul_le_mul_left (n*δ) card
  have t := Nat.mul_le_mul_left δ size
  linarith

theorem five_scale (lo : δ ≤ 2*l)
    (card : l*a ≤ 10*n*j) (size : r*z ≤ r*(n+a*a)+a*a*l) :
    (r*δ^2)*z ≤ (r*δ^2)*n + 400*n^2*j^2*r + 200*n^2*j^2*δ := by
  have h : δ*a ≤ 20*n*j :=
    (Nat.mul_le_mul_right a lo).trans (by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left 2 card).trans (le_of_eq (by ring)))
  have b := Nat.mul_le_mul_left r (Nat.mul_le_mul h h)
  have c := Nat.mul_le_mul_left δ (Nat.mul_le_mul h card)
  have t := Nat.mul_le_mul_left (δ^2) size
  linarith

end Spanning.Multi
