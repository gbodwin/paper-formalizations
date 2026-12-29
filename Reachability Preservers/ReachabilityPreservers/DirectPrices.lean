import ReachabilityPreservers.DirectFlow
namespace ReachabilityPreservers.Network.Direct
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ}

def prices : Cert.Dual V :=
  ⟨1/2,0,fun p e => if e.1=p.1 ∧ e.2 ≠ p.1 then 1 else 0,
    fun p _ v => if v=p.1 then 0 else 1⟩

theorem cut (h : good G Q d = true) (e : Edge V) :
    (∑ p ∈ Q, prices.price p e) ≤ 1 := by
  rw [good,decide_eq_true_eq] at h
  by_cases m : ∃ p ∈ Q, e.1=p.1
  · obtain ⟨p,g,u⟩ := m
    have z (q) (a : q ∈ Q) (n : q ≠ p) : prices.price q e = 0 := by
      have l : e.1 ≠ q.1 := fun w => n ((h.2.2.2 q a).2 p g (w.symm.trans u))
      simp [prices,l]
    rw [sum_eq_single_of_mem p g z]
    simp only [prices]
    split <;> simp
  push Not at m
  rw [sum_eq_zero (fun p g => by simp [prices,m p g])]
  exact zero_le_one

set_option synthInstance.maxSize 1024 in
theorem valid (h : good G Q d = true) : prices.good G Q d = true := by
  rw [Cert.Dual.good,decide_eq_true_eq]
  refine ⟨by simp [prices],fun e _ => cut h e,fun p m => ?_⟩
  rw [good,decide_eq_true_eq] at h
  have ne := (h.2.2.2 p m).1.symm
  refine ⟨le_rfl,?_,?_,?_⟩
  · simp [prices,ne]
  · intro e _
    simp only [prices]
    split
    next b => exact ⟨zero_le_one,fun g => (b.2 (g.symm.trans b.1)).elim⟩
    exact ⟨le_rfl,fun _ => rfl⟩
  intro i _ u v l
  rcases l with rfl|e
  · simp [prices]
  by_cases a : u=p.1 <;> by_cases b : v=p.1 <;> simp [prices,e,a,b]
  grind

theorem checked (h : good G Q d = true) :
    Cert.flowCheck G Q d (send G Q) prices = true := by
  rw [Cert.flowCheck,Bool.and_eq_true,Bool.and_eq_true,Cert.primal_iff,decide_eq_true_eq]
  refine ⟨⟨feasible h,valid h⟩,?_⟩
  rw [cost]
  simp [prices,Cert.Dual.amount,send]
  ring

theorem exact_cost (h : good G Q d = true) :
    (send G Q).Optimal G Q d ∧
    2*(send G Q).cost G = Q.card*(send G Q).scale ∧ (send G Q).scale ≤ 2*Q.card := by
  refine ⟨Cert.flow_optimal (checked h),?_,Nat.mul_le_mul_left 2 (card_le_card inter_subset_right)⟩
  rw [cost]
  change 2*((G ∩ Q).card * Q.card) = Q.card * (2*(G ∩ Q).card)
  ring
end ReachabilityPreservers.Network.Direct
