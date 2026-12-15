import OnlineReachabilityPreservers.ZoneFrostChoice

/-! The capacity ratio depends on the number of scores alone. The parameter controlling the number of labels occurs only in the retention bound. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.RankMesh
open WindowPair Finset
variable {p q T L G : ℕ} {s u : Finset (Fin p)} {a : Fin q → Fin p → ℕ} {b : Fin p → ℕ}
def cost (q T : ℕ) := budget q T * Price q
def charge (q : ℕ) := ratio q * Price q

variable {n M : ℕ}
theorem select (sets : Fin n → Finset (Fin p)) (A : Fin n → Fin q → Fin p → ℕ)
    (B : Fin n → Fin p → ℕ) (order : ∀ v j, Ordered (sets v) (A v j) (B v))
    (top : ∀ v i, B v i ≤ rank (sets v) i) (hn : 0 < n)
    (dense : n ≤ M) (mass : (∑ v, (sets v).card) = M)
    (hq : 0 < q) (ht : 0 < T) (small : ∀ i, (sets i).card/(M/n) < 2^(T^(2^q))) :
    ∃ W ≥ M/n, ∃ (size : Fin n → ℕ) (u : Fin n → Finset (Fin p)) (tag : Fin n → Fin p → ℕ),
      (∑ v, size v)*W ≤ charge q * ∑ v, (u v).card ∧ M ≤ cost q T * ∑ v, (u v).card ∧
      (∀ v, u v ⊆ sets v) ∧ (∀ v, ∀ i ∈ u v, tag v i < size v) ∧
      (∀ v j, ((u v).filter fun i => tag v i = j).card ≤ W) ∧
      (∀ v, Separate (sets v) (u v) (tag v) (B v)) ∧
      (∀ v j, Separate (sets v) (u v) (tag v) (A v j)) := by
  obtain ⟨c,selected,actual⟩ := common sets A B top hn dense mass hq ht small
  choose size cap u sub pay tag width fit sep each using fun v =>
    local_cost (Nat.div_pos dense hn) ht (order v) (top v) c
  refine ⟨capacity c (M/n),Nat.le_mul_of_pos_right _ (by positivity),size,u,tag,?_,?_,
    sub,width,fit,sep,each⟩
  · have bound := sum_le_sum (s:=univ) fun v _ => cap v
    rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum] at bound
    have credit := sum_le_sum (s:=univ) fun v _ => pay v
    rw [← mul_sum] at credit
    rw [charge,mul_assoc]
    apply le_trans _ (Nat.mul_le_mul_left _ credit)
    rw [ratio,add_mul,mul_assoc]
    exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ actual) le_rfl)
  have credit := sum_le_sum (s:=univ) fun v _ => pay v
  rw [← mul_sum] at credit
  rw [cost,mul_assoc]
  exact selected.trans (Nat.mul_le_mul_left _ credit)

end OnlineReachabilityPreservers.RankMesh
