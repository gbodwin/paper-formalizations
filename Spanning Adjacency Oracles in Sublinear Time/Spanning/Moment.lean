import Spanning.Color

/-! Center count in Claims 4.3 and Lemma 5.2. Finite version of the
exponential-moment argument with base two. -/
namespace Spanning.Color
open Finset

theorem near_one (D s d : ℕ) :
    (D+s)^d * D ≤ D^d * D + (D+s)^d * (d*s) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ = (D+s)^d * D * D + (D+s)^d * s * D := by ring
      _ ≤ (D^d * D + (D+s)^d * (d*s)) * D + (D+s)^d * s * D :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ = D^(d+1) * D + (D+s)^d * D * ((d+1)*s) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _
        (by rw [pow_succ]; exact Nat.mul_le_mul_left _ (Nat.le_add_right ..))) _

theorem block_moment {D s d : ℕ} (pos : 0 < D) (small : 2*d*s ≤ D) :
    (D+s)^d ≤ 2*D^d := by
  have half := Nat.mul_le_mul_left ((D+s)^d) small
  have h := near_one D s d
  rw [show (D+s)^d * (2*d*s) = 2*((D+s)^d * (d*s)) by ring] at half
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc 2]
  omega

theorem moment_bound {D s n K : ℕ} (dp : 0 < D) (sp : 0 < s) (small : s ≤ D)
    (budget : 4*n*s ≤ K*D) : (D+s)^n ≤ 2^K * D^n := by
  by_cases big : D ≤ 2*s
  · have a : n ≤ K := by
      apply Nat.le_of_mul_le_mul_right _ dp
      calc
        _ ≤ n*(2*s) := Nat.mul_le_mul_left _ big
        _ = 2*n*s := by ring
        _ ≤ 4*n*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        _ ≤ _ := budget
    calc
      _ ≤ (2*D)^n := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) a)
  let d := D/(2*s)
  have p : 0 < d := Nat.div_pos (by omega) (by omega)
  have lo : 2*d*s ≤ D := by rw [Nat.mul_comm 2,Nat.mul_assoc]; exact Nat.div_mul_le_self .. 
  have hi : D ≤ 4*d*s := by
    have next : D < (d+1)*(2*s) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*s)).mp (Nat.lt_succ_self d)
    apply next.le.trans
    calc
      _ ≤ (2*d)*(2*s) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have enough : n ≤ d*K := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4*s by omega)
    calc
      _ = 4*n*s := by ring
      _ ≤ K*D := budget
      _ ≤ K*(4*d*s) := Nat.mul_le_mul_left _ hi
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := d*K-n) dp)
  calc
    _ ≤ (D+s)^n * (D+s)^(d*K-n) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = ((D+s)^d)^K := by rw [← pow_add,Nat.add_sub_of_le enough,pow_mul]
    _ ≤ (2*D^d)^K := Nat.pow_le_pow_left (block_moment dp lo) _
    _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_assoc,← pow_add,Nat.add_sub_of_le enough]

end Spanning.Color
