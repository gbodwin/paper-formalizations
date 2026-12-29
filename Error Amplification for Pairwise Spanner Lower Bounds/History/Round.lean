import History.Force
open SimpleGraph Finset Amplification Amplification.Product
open scoped Classical
namespace History
noncomputable section
variable {m u k : ℕ}
open Extension
variable {N X : ℕ}

def A (k : ℕ) := volume k + 4
def B (k : ℕ) := A k * 2^k
def C (k : ℕ) := B k ^ (k+1)

lemma round (hk : 0 < k) (hx : 2 ≤ X) (fit : X ≤ N) (room : A k*N ≤ X^2) :
    ∃ u m : ℕ, 0 < u ∧ 0 < m ∧ volume k * u^2 * m^k ≤ N ∧ 2*u*m^k ≤ X ∧
      N ≤ B k * u^2 * m^k ∧ X ≤ B k * u * m^k := by
  let u := N/X
  have hu : 0 < u := Nat.div_pos fit (by omega)
  have lo : u * X ≤ N := Nat.div_mul_le_self _ _
  have hi : N ≤ 2*u*X := by
    have h : N < u*X+X := Nat.lt_div_mul_add (by omega)
    rw [mul_assoc]
    have := Nat.le_mul_of_pos_left X hu
    omega
  have size : A k * u^2 ≤ N := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < X^2 by positivity)
    calc
      _ = A k * (u*X)^2 := by ring
      _ ≤ A k * N^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo 2)
      _ = N * (A k*N) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ room
  obtain ⟨m,hm,mlo,mhi⟩ := Threshold.choose_scale
    (by unfold A; positivity : 0 < A k * u^2) (by decide : 0 < 1) hk (N := N) (by simpa)
  rw [one_mul] at mlo mhi
  have n : N ≤ B k * u^2 * m^k := mhi.trans_eq (by unfold B; ring)
  refine ⟨u,m,hu,hm,?_,?_,n,?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))).trans mlo
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*u by positivity)
    calc
      _ = 4*u^2*m^k := by ring
      _ ≤ A k*u^2*m^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
      _ ≤ _ := mlo.trans hi
  · apply Nat.le_of_mul_le_mul_left _ hu
    exact (lo.trans n).trans_eq (by ring)

lemma algebra (hk : 0 < k) (n : N ≤ B k * u^2 * m^k) (x : X ≤ B k * u * m^k) :
    N^(k-1)*X^2 ≤ C k * (u^2 * m^(k+1))^k := by
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left n (k-1)) (Nat.pow_le_pow_left x 2)).trans
  unfold C
  cases k with
  | zero => contradiction
  | succ j =>
    rw [Nat.add_sub_cancel]
    exact le_of_eq (by ring)

theorem subset_bound (hk : 0 < k) (hx : 2 ≤ X) (fit : X ≤ N) (room : A k*N ≤ X^2) :
    ∃ (G : SimpleGraph (Fin N)) (T : Finset (Fin N)), T.card = X ∧
      ∀ H, Spans G H (T ×ˢ T) (2*k-1) → N^(k-1)*X^2 ≤ C k * H.edgeFinset.card^k := by
  obtain ⟨u,m,hu,_,mn,mx,n,x⟩ := round hk hx fit room
  let : NeZero u := ⟨hu.ne'⟩
  have h : Target true N X (2*k-1) (u^2*m^(k+1) : ℕ) 1 := by
    apply pad (P := subset m u hk ×ˢ subset m u hk) (net m u k) (by norm_num)
      (show feasible true N X from ⟨hx,fit⟩) (order.trans mn)
    · simpa [count,square] using (budget hk).trans mx
    · intro H sp
      rw [one_mul]
      exact_mod_cast force hk H sp
  obtain ⟨G,P,⟨T,ht,rfl⟩,hard⟩ := h
  refine ⟨G,T,ht,?_⟩
  intro H sp
  have lb := hard H sp
  rw [one_mul] at lb
  apply (algebra hk n x).trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by exact_mod_cast lb) _)
end
end History
