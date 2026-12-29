import PathDiscrepancy.DeletingRate
import Mathlib.Data.Nat.Find

/-! Numerical conversion for the approved log loss. j counts the bits
of the original size. d is the largest integer still below the obstruction. -/
namespace PathDiscrepancy.Ordered

theorem bits {n m : ℕ} (large : 2^m ≤ n) :
    ∃ j : ℕ, m < j ∧ 2^(j-1) ≤ n ∧ n < 2^j := by
  have ex : ∃ j : ℕ, n < 2^j := ⟨n,Nat.lt_two_pow_self⟩
  let j := Nat.find ex
  have top : n < 2^j := Nat.find_spec ex
  have low : m < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (large.trans_lt top)
  exact ⟨j,low,le_of_not_gt (Nat.find_min ex (show j-1 < j by omega)),top⟩

theorem start_loss {k j n : ℕ} (big : 3200 + 32*k^2 < j) (exp : 2^(j-1) ≤ n) :
    2^68*j^2*(j*k*k)^4 < n := by
  by_contra! low
  have bad := Shortcuts.size_scale (by omega) exp low
  let m := j/32
  have q : 32 ≤ m := by unfold m; omega
  have lim : j ≤ 64*m := by unfold m; omega
  have small : k^2 ≤ m := by unfold m; omega
  have le : j*k*k < 2^(j/16) := by
    calc
      _ = j * k^2 := by ring
      _ ≤ 64*m*m := Nat.mul_le_mul lim small
      _ = 64*m^2 := by ring
      _ ≤ 64*2^m := Nat.mul_le_mul_left _ (Grid.Dyadic.large q).2
      _ = 2^(6+m) := by rw [pow_add]; rfl
      _ < _ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by unfold m; omega)
  exact le.not_ge bad

theorem private_rate {k j n : ℕ} (pos : 0 < k)
    (big : 3200 + 32*k^2 < j) (exp : 2^(j-1) ≤ n) :
    ∃ d : ℕ, k ≤ d ∧ 2^68*j^2*(j*k*d)^4 < n ∧ n ≤ 2^72*j^6*k^4*d^4 := by
  have small := start_loss big exp
  have jp : 0 < j := by omega
  let f := fun t : ℕ => 2^68*j^2*(j*k*t)^4
  have mono : Monotone f := fun _ _ h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 4)
  have ex : ∃ t, n ≤ f t := by
    refine ⟨n,?_⟩
    have p : n ≤ j*k*n := Nat.le_mul_of_pos_left n (Nat.mul_pos jp pos)
    have p' := p.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
    exact p'.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (Nat.pow_pos jp)))
  let t := Nat.find ex
  have top : n ≤ f t := Nat.find_spec ex
  have gt : k < t := lt_of_not_ge fun h => small.not_ge (top.trans (mono h))
  let d := t-1
  have low : f d < n := lt_of_not_ge (Nat.find_min ex (show d < t by unfold d; omega))
  refine ⟨d,by unfold d; omega,low,top.trans ?_⟩
  calc
    _ ≤ f (2*d) := mono (by unfold d; omega)
    _ = _ := by unfold f; ring

end PathDiscrepancy.Ordered
