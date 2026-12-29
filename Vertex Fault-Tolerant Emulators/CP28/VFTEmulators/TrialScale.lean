import VFTEmulators.RareDigits
namespace VFTEmulators.Stream
open VFTEmulators.Inter
open scoped Classical
noncomputable section
variable {k f : ℕ}

def upper (n f k : ℕ) :=
  let g := 2*k*f
  4*g + (2*n+1)*(1073741824*k^4*n^2+1)*(g+1)

theorem scale_limit (n f : ℕ) (hk : 0 < k) : speed n f k ≤ upper n f k := by
  let g := 2*k*f
  let p := 1073741824*k^4*n^2
  have l : logN n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have a : VFTEmulators.Inter.scale k (8*logN n) (logN n) ≤ p+1 := by
    rw [explicitScale]
    apply le_trans _ (Nat.le_succ p)
    unfold p;gcongr
  have b : g^(k/2) ≤ (g+1)^k := (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.div_le_self ..))
  by_contra! bad
  apply (exactChoice n g hk).2 _ bad
  refine ⟨Nat.le_add_right ..,?_⟩
  unfold level
  rw [← mul_assoc,mul_comm n 2]
  calc
    _ ≤ 2*n*((p+1)^k*(g+1)^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left a _) b)
    _ < (2*n+1)*((p+1)^k*(g+1)^k) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity)
    _ ≤ (2*n+1)^k*((p+1)^k*(g+1)^k) :=
      Nat.mul_le_mul_right _ (Nat.le_self_pow hk.ne' _)
    _ ≤ _ := by
      rw [← mul_assoc,← mul_pow,← mul_pow]
      exact Nat.pow_le_pow_left (Nat.le_add_left ..) _

def tune (n f k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | i+1 =>
    let a := tune n f k i
    let g := 2*k*f
    (if legal n g k a.1 then a.1 else a.1+1,a.2+(16*k+64))

theorem tune_eq (n f : ℕ) (hk : 0 < k) (i : ℕ) :
    tune n f k i = (min i (speed n f k),1+i*(16*k+64)) := by
  induction i with
  | zero => simp [tune]
  | succ i ih =>
    let d := speed n f k
    have h : legal n (2*k*f) k d ∧ ∀ j < d, ¬legal n (2*k*f) k j := exactChoice _ _ hk
    simp only [tune,ih,Nat.succ_mul i,← add_assoc]
    by_cases le : i < d
    · rw [min_eq_left le.le,min_eq_left le,ite_eq_right (h.2 _ le)]
    rw [min_eq_right (le_of_not_gt le),min_eq_right (by change d ≤ i+1;omega),ite_eq_left h.1]

theorem tuned (n f : ℕ) (hk : 0 < k) :
    tune n f k (upper n f k) = (speed n f k,1+upper n f k*(16*k+64)) := by
  rw [tune_eq _ _ hk,min_eq_right (scale_limit _ _ hk)]
end
end VFTEmulators.Stream
