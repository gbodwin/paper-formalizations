import Spanning.Fixed

namespace Spanning.Random
variable {m w : ℕ}

/-- At step k the two arithmetic registers are the index and its
power of two. The second component counts doublings. -/
def findWidth (m : ℕ) : ℕ → ℕ → ℕ → Option ℕ × ℕ
| 0, k, a => (if m ≤ a then some k else none,0)
| r+1, k, a =>
  if m ≤ a then (some k,0)
  else
    let z := findWidth m r (k+1) (a+a)
    (z.1,z.2+1)

theorem findWidth_ok (m k r : ℕ) :
    let l := Nat.clog 2 m
    let z := findWidth m r k (2^k)
    z.1 = (if l ≤ k+r then some (max k l) else none) ∧ z.2 ≤ r := by
  intro l
  induction r generalizing k with
  | zero =>
    rw [findWidth]
    by_cases a : l ≤ k
    · have p := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp a
      simp [a,p]
    · have p := mt (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr a
      simp [a,p]
  | succ r ih =>
    rw [findWidth]
    by_cases h : m ≤ 2^k
    · have a : l ≤ k := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
      rw [ite_eq_left h]
      dsimp only
      rw [ite_eq_left (show l ≤ k+(r+1) by omega),max_eq_left a]
      exact ⟨rfl,Nat.zero_le _⟩
    · have a : k < l := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
      rw [ite_eq_right h,show 2^k+2^k = 2^(k+1) by rw [pow_succ];omega]
      have z := ih (k+1)
      dsimp only at z ⊢
      rw [z.1,show k+1+r = k+(r+1) by omega,max_eq_right a,max_eq_right a.le]
      exact ⟨rfl,Nat.succ_le_succ z.2⟩

def width (m w : ℕ) := findWidth m w 0 1

theorem width_eq (m w : ℕ) :
    (width m w).1 = (if Nat.clog 2 m ≤ w then some (Nat.clog 2 m) else none) ∧
    (width m w).2 ≤ w := by
  simpa [width] using findWidth_ok m 0 w

theorem floor_bin (p : 0 < m) (h : m < 2^w) :
    ((width (m+1) w).1.map (fun z => z-1)) = some (Nat.log 2 m) := by
  have a := Nat.pow_log_le_self 2 (Nat.ne_of_gt p)
  have b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have c : Nat.log 2 m < Nat.clog 2 (m+1) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  have d : Nat.clog 2 (m+1) ≤ Nat.log 2 m+1 := Nat.clog_le_of_le_pow b
  rw [(width_eq _ _).1,ite_eq_left (Nat.clog_le_of_le_pow h),Option.map_some]
  exact congrArg some (by omega : Nat.clog 2 (m+1)-1 = Nat.log 2 m)

end Spanning.Random
