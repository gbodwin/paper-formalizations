import OnlineReachabilityPreservers.ZoneFrostLocal

/-! Averaging with two bounds chooses a common width carrying enough mass and charging capacity only to that mass. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open WindowPair Finset
variable {p q T L G : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
theorem choose_paid {ι : Type} [Fintype ι] {B M A : ℕ}
    (m d : ι → ℕ) (cover : M ≤ ∑ i, m i) (total : (∑ i, d i) ≤ A*M)
    (count : Fintype.card ι ≤ B) (pm : 0 < M) (pa : 0 < A) :
    ∃ i, M ≤ 4*B*m i ∧ d i ≤ 4*A*m i := by
  have pb : 0 < B := by
    by_contra! e
    have z : Fintype.card ι = 0 := by omega
    have := Fintype.card_eq_zero_iff.mp z
    simp at cover
    omega
  by_contra bad
  have each (i) : 4*(A*B*m i) ≤ A*M+B*d i := by
    by_cases ok : M ≤ 4*B*m i
    · have gt : 4*A*m i < d i := lt_of_not_ge fun le => bad ⟨i,ok,le⟩
      exact le_trans (show 4*(A*B*m i) = B*(4*A*m i) by ring).le
        (le_trans (Nat.mul_le_mul_left B gt.le) (Nat.le_add_left ..))
    exact le_trans (show 4*(A*B*m i) = A*(4*B*m i) by ring).le
      (le_trans (Nat.mul_le_mul_left A (le_of_not_ge ok)) (Nat.le_add_right ..))
  have all := sum_le_sum (s:=univ) fun i _ => each i
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum] at all
  have upper := all.trans (Nat.add_le_add (Nat.mul_le_mul_right _ count) (Nat.mul_le_mul_left B total))
  rw [← mul_assoc B, mul_comm B A] at upper
  have := Nat.mul_le_mul_left (A*B) cover
  have : 0 < A*B*M := by positivity
  omega

variable {n M : ℕ}
def budget (q T : ℕ) := 4*(K q * power q T)
def ratio (q : ℕ) := 2*(4*(2+K q))+2

theorem common (sets : Fin n → Finset (Fin p)) (A : Fin n → Fin q → Fin p → ℕ)
    (B : Fin n → Fin p → ℕ) (top : ∀ v i, B v i ≤ rank (sets v) i) (hn : 0 < n)
    (dense : n ≤ M) (mass : (∑ v, (sets v).card) = M)
    (hq : 0 < q) (ht : 0 < T) (small : ∀ i, (sets i).card/(M/n) < 2^(T^(2^q))) :
    ∃ c : Code q T, M ≤ budget q T * ∑ i, (group (sets i) (A i) (B i) (M/n) c).card ∧
      (∑ i, fee (sets i) (M/n) c) ≤ 4*(2+K q)*∑ i, (group (sets i) (A i) (B i) (M/n) c).card := by
  refine choose_paid _ _ ?_ ?_ (count hq ht) (hn.trans_le dense) (by omega)
  · rw [sum_comm]
    exact mass.ge.trans (sum_le_sum fun i _ => cover ht (top i) (small i))
  rw [sum_comm]
  refine le_trans (sum_le_sum fun i _ => total (sets i) (M/n) hq ht) ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,mass,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,add_mul]
  have := Nat.mul_div_le M n
  omega

end OnlineReachabilityPreservers.RankMesh
