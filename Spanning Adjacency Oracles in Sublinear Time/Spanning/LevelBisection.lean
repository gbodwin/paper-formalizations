import Spanning.LevelReached

namespace Spanning.Levels
variable {n k j : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [FloorSemiring K] {r : K}

/-- Each query asks whether the unknown target is at least
the midpoint. The interval has length 2^h and excludes its upper end. -/
def bisect (test : ℕ → Bool) (cost : ℕ) : ℕ → ℕ → Memory.CPU.Task ℕ
| 0,lo => ⟨lo,1⟩
| h+1,lo =>
  let mid := lo+2^h
  let y := bisect test cost h (if test mid then mid else lo)
  ⟨y.val,y.steps+cost+8⟩

theorem bisect_ok {t : ℕ} {test : ℕ → Bool} (cost : ℕ)
    (yes : ∀ i, test i = true ↔ i ≤ t)
    (h lo : ℕ) (low : lo ≤ t) (high : t < lo+2^h) :
    (bisect test cost h lo).val = t ∧
      (bisect test cost h lo).steps = 1+h*(cost+8) := by
  induction h generalizing lo with
  | zero =>
    simp only [pow_zero] at high
    simp [bisect,show lo = t by omega]
  | succ h ih =>
    rw [pow_succ] at high
    let m := if test (lo+2^h) then lo+2^h else lo
    have b : m ≤ t ∧ t < m+2^h := by
      unfold m
      split
      · rename_i ok
        exact ⟨(yes _).mp ok,by omega⟩
      · rename_i no
        exact ⟨low,lt_of_not_ge (fun e => no ((yes _).mpr e))⟩
    obtain ⟨a,c⟩ := ih m b.1 b.2
    unfold m at a c
    simp only [bisect,a,c,Nat.succ_mul,add_assoc,and_self]

def compareRoot (n k j i : ℕ) :=
  decide (i^(k+1)*n ≤ (2^j)^(k+1))

theorem compare_root (h : 1 ≤ r) (e : r^(k+1) = n) (j i : ℕ) :
    compareRoot n k j i = true ↔ i ≤ threshold (selection h) j := by
  have pos := zero_lt_one.trans_le h
  simp only [threshold,selection,compareRoot,decide_eq_true_eq,← div_eq_mul_inv]
  rw [Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg _) pos.le),le_div_iff₀ pos,
    ← pow_le_pow_iff_left₀ (show 0 ≤ (i:K)*r by positivity) (Nat.cast_nonneg _) (Nat.succ_ne_zero k),
    mul_pow,e]
  norm_cast

theorem root_grid (h : 1 ≤ r) (e : r^(k+1) = n) (j c : ℕ) :
    let q := bisect (compareRoot n k j) c (j+1) 0
    q.val = threshold (selection h) j ∧ q.steps = 1+(j+1)*(c+8) := by
  have a : threshold (selection h) j ≤ 2^j := by
    unfold threshold
    apply Nat.floor_le_of_le
    simpa using mul_le_mul_of_nonneg_left (selection h).small
      (Nat.cast_nonneg (α := K) (2^j))
  apply bisect_ok c (compare_root h e j) _ _ (Nat.zero_le _)
  rw [pow_succ]
  have := Nat.two_pow_pos j
  omega

end Spanning.Levels
