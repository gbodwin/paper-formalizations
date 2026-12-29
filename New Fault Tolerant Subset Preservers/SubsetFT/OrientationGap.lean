import SubsetFT.DenseCore
namespace SubsetFT.Suffix
open Rect Uniform

theorem cubic (r : Nat) (h : 10 ≤ r) : r^3 ≤ 2^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases eq : r = 9
    · subst r;decide
    have := ih (by omega)
    have e := Nat.pow_le_pow_left (show 10*(r+1) ≤ 11*r by omega) 3
    rw [Nat.mul_pow,Nat.mul_pow] at e
    rw [Nat.pow_succ 2]
    omega

theorem large (C N : Nat) : ∃ k, N < k ∧ 1 < k ∧ 9*(C*(height (k^3))^2) < k := by
  let r := N+144*C+10
  have h : 10 ≤ r := by unfold r;omega
  have a : 144*C < r := by unfold r;omega
  have b : r < 2^r := Nat.lt_two_pow_self
  refine ⟨2^r,by unfold r at *;omega,by omega,?_⟩
  have eq : height ((2^r)^3) = r*3+1 := by rw [height,← Nat.pow_mul,Nat.log2_two_pow]
  calc
    9*(C*height ((2^r)^3)^2) ≤ 9*(C*(4*r)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = 144*C*r^2 := by rw [Nat.mul_pow,show 144 = 9*4^2 by rfl];ac_rfl
    _ < r*r^2 := Nat.mul_lt_mul_of_pos_right a (Nat.pow_pos (by omega))
    _ = r^3 := by rw [Nat.pow_succ r 2,Nat.mul_comm r]
    _ ≤ 2^r := cubic r h

/-- Exact obstruction to the unswapped construction, not to either theorem.
S = V and |T| = 1. Any H₁ on S ∪ R is too large on this family, even
after allowing an arbitrary constant and both logarithmic factors. -/
theorem orientationGap (dir : Bool) (C N : Nat) :
    ∃ (n : Nat) (S T : Hit.V n), N < n ∧ S.Nodup ∧ T.Nodup ∧ S.length = n ∧ T.length = 1 ∧
      Regime dir (dense dir n) (unit n) ∧
      ∀ (R : Hit.V n) H, Preserves (dense dir n) H (unit n)
        (productPairs (S ++ R) (S ++ R)) (single true true) →
      ∀ D, Covers dir H D → (C*(height n)^2)^3*n^4*(S.length*T.length) < D.length^3 := by
  obtain ⟨k,h,g,z⟩ := large C N
  have pos : 0 < k := by omega
  have b : k ≤ k^3 := by simpa using Nat.pow_le_pow_right pos (show 1 ≤ 3 by decide)
  let n := k^3
  have hn : 2 ≤ n := by unfold n;omega
  refine ⟨n,List.finRange n,[⟨0,by omega⟩],by omega,List.nodup_finRange _,by simp,
    List.length_finRange,rfl,admissible _ _,?_⟩
  intro R H keepAll D cov
  have q := quadratic hn _ (fun i => List.mem_append_left R (List.mem_finRange i)) keepAll cov
  have big := Nat.pow_le_pow_left q 3
  rw [(imbalance k pos).2,Nat.mul_pow] at big
  have e := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left z (n:=3) (by decide))
    (show 0 < n^4*(n*1) by exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
  have f := Nat.lt_of_lt_of_le e big
  rw [Nat.mul_pow 9, Nat.mul_assoc (9^3)] at f
  rw [List.length_finRange,List.length_cons,List.length_nil]
  apply Nat.lt_of_mul_lt_mul_left (a:=9^3)
  simpa only [Nat.mul_assoc] using f
end SubsetFT.Suffix
