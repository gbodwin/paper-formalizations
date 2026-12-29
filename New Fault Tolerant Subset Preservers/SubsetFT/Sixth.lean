import SubsetFT.Classes
namespace SubsetFT.Multi
open Rect Directed Sharp
variable {n K B k h : Nat}

theorem parameters (le : k ≤ n) (hk : 0 < k) :
    ∃ K B, 0 < K ∧ 0 < B ∧ k < K*K ∧ K*K ≤ 4*k ∧
      n ≤ K*B*B*B ∧ K*B^3 ≤ 40*n := by
  obtain ⟨K,_,hK,_,lim,sq,_,_⟩ := threshold le hk
  obtain ⟨B,hB,low,high⟩ := rounding (Nat.succ_pos (n/K))
  refine ⟨K,B,hK,hB,lim,sq,?_,?_⟩
  · have := (Nat.div_lt_iff_lt_mul hK).mp low
    apply Nat.le_trans (Nat.le_of_lt this)
    apply Nat.le_of_eq
    ac_rfl
  · apply Nat.le_trans (Nat.mul_le_mul_left K high)
    have := Nat.mul_div_le n K
    have : K ≤ K*K := by simpa using Nat.mul_le_mul_left K (show 1 ≤ K from hK)
    rw [Nat.mul_left_comm K 8,Nat.mul_succ]
    omega

theorem sixth (sq : K*K ≤ 4*k) (upper : K*B^3 ≤ 40*n) {m : Nat}
    (le : m ≤ 87*(h*n*K*K*B)) :
    m^6 ≤ (1392*h)^6*n^8*k^5 := by
  have eq : (87*(h*n*K*K*B))^6 =
      (87*h)^6*n^6*(K*K)^5*(K*B^3)^2 := by
    simp only [Nat.mul_pow,← Nat.pow_mul,Nat.reduceMul]
    rw [show K^6 = K^5*K by rw [Nat.pow_succ],Nat.pow_two]
    ac_rfl
  apply Nat.le_trans (Nat.pow_le_pow_left le 6)
  rw [eq]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sq 5))
    (Nat.pow_le_pow_left upper 2))
  rw [Nat.mul_pow 87,Nat.mul_pow 4,Nat.mul_pow 40,Nat.mul_pow 1392,
    show n^8 = n^6*n^2 by rw [← Nat.pow_add]]
  have c : 87^6*4^5*40^2 ≤ (1392:Nat)^6 := by decide
  refine Nat.le_trans ?_ (Nat.le_trans (Nat.mul_le_mul_right (h^6*(n^6*n^2)*k^5) c) ?_)
  · exact Nat.le_of_eq (by ac_rfl)
  · exact Nat.le_of_eq (by ac_rfl)

theorem costs (hK : 0 < K) (hB : 0 < B) (hh : 0 < h) (hk : k ≤ K*K)
    {a c u v l : Nat} (ha : a ≤ n*k) (hc : c ≤ n*K)
    (hl : l ≤ k*(2*n*B)+(n+k*(2*n)))
    (hu : u*(K*B) ≤ K*(h*n)*(K*B)*(K*B) +
      2*(k*(n*(h*(2*(3*(K*B*B+2))+1)))) + a*2*(K*B))
    (hv : v*B ≤ k*(h*n)*B*B +
      2*(K*(n*(h*(2*(3*(K*B*B+2))+1)))) + c*2*B) :
    u+v+l ≤ 87*(h*n*K*K*B) := by
  let z := h*n*K*K*B
  have k1 : n*K ≤ n*K*K := by simpa using Nat.mul_le_mul_left (n*K) (show 1 ≤ K from hK)
  have k2 : n ≤ n*K := by simpa using Nat.mul_le_mul_left n (show 1 ≤ K from hK)
  have k3 : n*K*K*B ≤ z := by
    simpa [z,Nat.mul_assoc] using Nat.mul_le_mul_right (n*K*K*B) (show 1 ≤ h from hh)
  have k4 : n*K*K ≤ z := Nat.le_trans
    (by simpa using Nat.mul_le_mul_left (n*K*K) (show 1 ≤ B from hB)) k3
  have nk : n*k ≤ n*K*K := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left n hk
  have big : 0 < K*B*B := Nat.mul_pos (Nat.mul_pos hK hB) hB
  have bank := Nat.mul_le_mul_left n (Nat.mul_le_mul_left h
    (show 2*(3*(K*B*B+2))+1 ≤ 19*(K*B*B) by omega))
  have au : u ≤ 41*z := by
    have one : K*(h*n)*(K*B)*(K*B) = z*(K*B) := by unfold z; ac_rfl
    have two : 2*(k*(n*(h*(2*(3*(K*B*B+2))+1)))) ≤ 38*(z*(K*B)) := by
      apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk bank))
      rw [show 38 = 2*19 by decide]
      exact Nat.le_of_eq (by unfold z; ac_rfl)
    have three : a*2*(K*B) ≤ 2*(z*(K*B)) := by
      rw [Nat.mul_comm a,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hK hB)
    rw [Nat.mul_assoc 41]
    omega
  have av : v ≤ 41*z := by
    have one : k*(h*n)*B*B ≤ z*B := by
      apply Nat.le_trans (Nat.mul_le_mul_right B (Nat.mul_le_mul_right B
        (Nat.mul_le_mul_right (h*n) hk)))
      exact Nat.le_of_eq (by unfold z; ac_rfl)
    have two : 2*(K*(n*(h*(2*(3*(K*B*B+2))+1)))) ≤ 38*(z*B) := by
      apply Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left K bank))
      rw [show 38 = 2*19 by decide]
      exact Nat.le_of_eq (by unfold z; ac_rfl)
    have three : c*2*B ≤ 2*(z*B) := by
      rw [Nat.mul_comm c,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    apply Nat.le_of_mul_le_mul_right _ hB
    rw [Nat.mul_assoc 41]
    omega
  rw [show k*(2*n*B) = 2*(n*k*B) by ac_rfl,show k*(2*n) = 2*(n*k) by ac_rfl] at hl
  have := Nat.mul_le_mul_right B nk
  omega
end SubsetFT.Multi
