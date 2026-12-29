import SubsetFT.Partition
namespace SubsetFT.Directed
variable {n K B k m : Nat}

theorem threshold (le : k ≤ n) (hk : 0 < k) :
    ∃ K B, 0 < K ∧ 0 < B ∧ k < K*K ∧ K*K ≤ 4*k ∧ n ≤ K*B*B ∧ K*B*B ≤ 6*n := by
  have inc : ∀ u, (u.sqrt+1)*(u.sqrt+1) ≤ 2*u+2 := by
    intro u
    have a := Nat.sqrt_le u
    have b : u.sqrt+u.sqrt ≤ u.sqrt*u.sqrt+1 := by
      cases u.sqrt with
      | zero => decide
      | succ a => rw [Nat.succ_mul,Nat.mul_succ]; omega
    rw [Nat.succ_mul,Nat.mul_succ]
    omega
  let K := k.sqrt+1
  let B := (n/K).sqrt+1
  have lim : K*K ≤ 4*k := Nat.le_trans (inc k) (by omega)
  have small : K ≤ 2*n := by
    have s : k.sqrt ≤ k := by
      have h := Nat.sqrt_le k
      generalize k.sqrt = j at *
      cases j with
      | zero => omega
      | succ r =>
        have : r+1 ≤ (r+1)*(r+1) := by rw [Nat.succ_mul]; omega
        omega
    unfold K; omega
  refine ⟨K,B,Nat.succ_pos _,Nat.succ_pos _,Nat.lt_succ_sqrt k,lim,?_,?_⟩
  · rw [Nat.mul_assoc,Nat.mul_comm K]
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_sqrt (n/K)))
  · rw [Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left K (inc (n/K)))
    have := Nat.mul_div_le n K
    rw [Nat.mul_add,Nat.mul_left_comm K 2]
    omega

theorem price (hK : 0 < K) (hB : 0 < B) (low : n ≤ K*B*B)
    {a c u v l : Nat} (ha : a ≤ n*(K*K)) (hc : c ≤ n*K) (hk : k ≤ K*K)
    (hl : l ≤ n+k*(2*n))
    (hu : u*(K*B) ≤ K*n*(K*B)*(K*B) + a*(2*n) + a*2*(K*B))
    (hv : v*B ≤ k*n*B*B + c*(2*n) + c*2*B) :
    u+v+l ≤ 13*(n*K*K*B) := by
  let z := n*K*K*B
  have k1 : n*K ≤ n*K*K := by simpa using Nat.mul_le_mul_left (n*K) (show 1 ≤ K from hK)
  have k2 : n ≤ n*K := by simpa using Nat.mul_le_mul_left n (show 1 ≤ K from hK)
  have k3 : n*K*K ≤ z := by simpa [z] using Nat.mul_le_mul_left (n*K*K) (show 1 ≤ B from hB)
  rw [← Nat.mul_assoc] at ha
  have au : u ≤ 5*z := by
    have one : K*n*(K*B)*(K*B) = z*(K*B) := by unfold z; ac_rfl
    have two : a*(2*n) ≤ 2*(z*(K*B)) := by
      apply Nat.le_trans (Nat.mul_le_mul ha (Nat.mul_le_mul_left 2 low))
      apply Nat.le_of_eq; unfold z; ac_rfl
    have three : a*2*(K*B) ≤ 2*(z*(K*B)) := by
      rw [Nat.mul_comm a,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_trans ha k3))
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hK hB)
    rw [Nat.mul_assoc 5]
    omega
  have av : v ≤ 5*z := by
    have one : k*n*B*B ≤ z*B := by
      apply Nat.le_trans (Nat.mul_le_mul_right B (Nat.mul_le_mul_right B
        (Nat.mul_le_mul_right n hk)))
      apply Nat.le_of_eq; unfold z; ac_rfl
    have two : c*(2*n) ≤ 2*(z*B) := by
      apply Nat.le_trans (Nat.mul_le_mul hc (Nat.mul_le_mul_left 2 low))
      apply Nat.le_of_eq; unfold z; ac_rfl
    have three : c*2*B ≤ 2*(z*B) := by
      rw [Nat.mul_comm c,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    apply Nat.le_of_mul_le_mul_right _ hB
    rw [Nat.mul_assoc 5]
    omega
  have last : k*(2*n) ≤ 2*(n*K*K) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ hk)
    apply Nat.le_of_eq; ac_rfl
  change _ ≤ 13*z
  omega

theorem fourth (upper : K*B*B ≤ 6*n) (sq : K*K ≤ 4*k)
    (h : m ≤ 13*(n*K*K*B)) :
    m^4 ≤ 91^4*n^6*k^3 := by
  calc
    m^4 ≤ (13*(n*K*K*B))^4 := Nat.pow_le_pow_left h _
    _ = 13^4*n^4*((K*K)^3*(K*B*B)^2) := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
      ac_rfl
    _ ≤ 13^4*n^4*((4*k)^3*(6*n)^2) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.pow_le_pow_left sq _) (Nat.pow_le_pow_left upper _))
    _ = (13^4*4^3*6^2)*n^6*k^3 := by
      rw [Nat.mul_pow 4,Nat.mul_pow 6,show n^6 = n^4*n^2 from Nat.pow_add n 4 2]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
end SubsetFT.Directed
