import Spanning.LevelRaise
import Spanning.LevelLess

namespace Spanning.Levels.Limb
variable {n k j : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {r : K}

def productCost (d : ℕ) := 2*powCost (d+1)+10*(d+2)+12

def powerTest (n k j i : ℕ) : Memory.CPU.Task Bool :=
  let b := 2^(j+1)
  if i < b then
    let u := powerTimes b i n (k+1)
    let v := powerTimes b (2^j) 1 (k+1)
    let t := scan true u.val v.val
    ⟨t.val,u.steps+v.steps+t.steps+11⟩
  else ⟨false,2⟩

theorem power_test (wide : n ≤ 2^j) (h : 1 ≤ r) (e : r^(k+1) = n) (i : ℕ) :
    ((powerTest n k j i).val = true ↔ i ≤ threshold (selection h) j) ∧
      (powerTest n k j i).steps ≤ productCost (k+1) := by
  let b := 2^(j+1)
  have high : 2^j < b := by
    unfold b
    rw [pow_succ]
    have := Nat.two_pow_pos j
    omega
  have hb : 1 < b := lt_of_le_of_lt (Nat.two_pow_pos _) high
  by_cases hi : i < b
  · obtain ⟨u,a,l,s⟩ := power_times hb hi (wide.trans_lt high) (k+1)
    obtain ⟨v,c,m,t⟩ := power_times hb high hb (k+1)
    obtain ⟨eq,cost⟩ := scan_ok true u v (l.trans m.symm)
    rw [a,c,mul_one] at eq
    rw [l] at cost
    unfold b at *
    simp only [powerTest,hi,ite_true,eq,cost,s,t]
    constructor
    · rw [← compare_root h e j i,compareRoot,decide_eq_true_eq,Rel]
      simp only [and_true,← le_iff_lt_or_eq]
    · unfold productCost
      omega
  · have a : threshold (selection h) j ≤ 2^j := by
      unfold threshold
      apply Nat.floor_le_of_le
      simpa using mul_le_mul_of_nonneg_left (selection h).small
        (Nat.cast_nonneg (α := K) (2^j))
    have no := not_le.mpr ((a.trans_lt high).trans_le (le_of_not_gt hi))
    unfold b at hi
    simp only [powerTest,hi,ite_false,no,Bool.false_eq_true,iff_self,true_and]
    unfold productCost
    omega

end Spanning.Levels.Limb
