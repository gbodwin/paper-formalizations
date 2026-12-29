import SubsetFT.Uniform
namespace SubsetFT.Uniform
variable {n m L d r : Nat}

theorem mark (n m : Nat) : (m+1)*bin (n+1) (m+1) = (n+1)*bin n m := by
  induction n generalizing m with
  | zero => cases m <;> simp [bin]
  | succ n ih =>
    cases m with
    | zero =>
      have h := ih 0
      rw [bin.eq_3 (n+1) 0]
      simp only [bin.eq_1,Nat.mul_one] at h ⊢; omega
    | succ k =>
      have a := ih (k+1)
      have b := ih k
      have e := congrArg ((n+1)*·) (show bin (n+1) (k+1) = _ from bin.eq_3 n k)
      rw [Nat.mul_add] at e
      rw [bin.eq_3 (n+1) (k+1),Nat.mul_add,Nat.succ_mul (k+1) (bin (n+1) (k+1)),
        Nat.succ_mul (n+1)]
      omega

theorem step (e : r < n) (m : Nat) : n * bin r m ≤ (n-m)*bin (r+1) m := by
  cases m with
  | zero => simp [bin]
  | succ m =>
    have h := mark r m
    have u : (r+1)*bin r m ≤ n*bin r m := Nat.mul_le_mul_right (bin r m) e
    rw [Nat.sub_mul,h,bin,Nat.mul_add]
    omega

theorem mono (h : m ≤ n) (k : Nat) : bin m k ≤ bin n k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step h ih =>
    cases k with
    | zero => simp [bin]
    | succ k => rw [bin.eq_3 _ k]; omega

theorem ratio (l : L ≤ n) (m : Nat) :
    n^L * bin (n-L) m ≤ (n-m)^L * bin n m := by
  induction L with
  | zero => simp
  | succ L ih =>
    have eq : n-(L+1)+1 = n-L := by omega
    have e := step (r := n-(L+1)) (n := n) (by omega) m
    rw [eq] at e
    rw [Nat.pow_succ,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left _ e)
    rw [Nat.mul_left_comm,Nat.pow_succ,Nat.mul_comm ((n-m)^L),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (ih (by omega))

theorem growth (a b k : Nat) : (a+k*b)*a^k ≤ a*(a+b)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply Nat.le_trans _ (show ((a+k*b)*a^k)*(a+b) ≤ a*(a+b)^(k+1) by
      rw [Nat.pow_succ,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ ih)
    rw [Nat.pow_succ,Nat.succ_mul,← Nat.add_assoc,← Nat.mul_assoc,Nat.mul_right_comm _ (a^k) a,
      Nat.mul_right_comm _ (a^k) (a+b)]
    apply Nat.mul_le_mul_right
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm b a]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_add_right _ _)) _

theorem halve (hn : 0 < n) (le : m ≤ n) (k : Nat) (budget : n ≤ k*m) :
    2*(n-m)^k ≤ n^k := by
  by_cases ea : n = m
  · subst n
    cases k with
    | zero => simp at budget; omega
    | succ k => simp
  have a : 0 < n-m := by omega
  have z := growth (n-m) m k
  rw [Nat.sub_add_cancel le] at z
  apply Nat.le_of_mul_le_mul_left _ a
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) z

theorem decay (hn : 0 < n) (le : m ≤ n) (budget : n ≤ r*m) (d : Nat) (lim : d*r ≤ n) :
    2^d * bin (n-d*r) m ≤ bin n m := by
  have z := Nat.pow_le_pow_left (halve hn le r budget) d
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm r d] at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hn (n := d*r))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ratio lim m))
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ z
end SubsetFT.Uniform
