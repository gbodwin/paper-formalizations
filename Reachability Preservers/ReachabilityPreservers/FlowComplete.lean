import ReachabilityPreservers.Probes
namespace ReachabilityPreservers.Network
open Finset FM Cert Rounding
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ}
  {z : Dual V} {x : Table V}

set_option synthInstance.maxSize 1024 in
theorem separate (w : Weights G z) (h : ∀ y, Sat (domain G Q d) y →
      objective G x + (-z.amount Q + ∑ p ∈ Q, account G d z y p) ≤ objective G y) :
    z.good G Q d = true ∧ objective G x ≤ z.amount Q := by
  let c := objective G x + -z.amount Q
  constructor
  · rw [Dual.good,decide_eq_true_eq]
    refine ⟨w.reward,?_,?_⟩
    · intro e m
      apply slope (c := c)
      intro r u
      have k := h _ (ok (.cap e) u)
      rw [cap w,← add_assoc] at k
      simpa [objective,c,probe,m] using k
    intro p m
    have o : 2*z.reward-z.penalty p+(z.pot p 0 p.1-z.pot p d p.2) ≤ 0 := by
      apply slope (c := c)
      intro r u
      have k := h _ (ok (.val p) u)
      rw [val G m,← add_assoc] at k
      simpa [objective,c,probe] using k
    refine ⟨w.penalties _,by linarith,fun e _ => ⟨w.costs _ _,fun l =>
      w.outside _ _ (by simp [arcs,l])⟩,?_⟩
    intro i l a b f
    have j : z.pot p (i+1) b-z.pot p i a-z.price p (a,b) ≤ 0 := by
      apply slope (c := c)
      intro r u
      have k := h _ (ok (.arc p i (a,b)) u)
      rw [arc w m l f,← add_assoc] at k
      simpa [objective,c,probe] using k
    rw [show (if (a,b) ∈ G then z.price p (a,b) else 0) = z.price p (a,b) by
      split
      · rfl
      next ne => exact (w.outside p _ (by simp [arcs,ne])).symm]
    exact sub_nonpos.mp j
  have k := h (fun _ => 0) (domain_iff.mpr fun _ _ => le_rfl)
  simpa [objective,account,collect,flow,budget,← sub_eq_add_neg] using k

theorem flow_complete (yes : ∃ y : LP V, y.Feasible G Q d) :
    ∃ y z, flowCheck G Q d y z = true := by
  obtain ⟨y,e,u,_⟩ := Rounding.integral (Subset.refl G) (can_flow.mp yes)
  obtain ⟨x,z,h,w,a⟩ := optimal_price ⟨_,lift e u⟩
  obtain ⟨j,b⟩ := separate w a
  obtain ⟨v,m,l⟩ := lower h
  refine ⟨v,z,?_⟩
  simp only [flowCheck,Bool.and_eq_true,primal_iff,decide_eq_true_eq]
  refine ⟨⟨m,j⟩,le_antisymm ?_ (Cert.lower m j)⟩
  rw [l,mul_comm]
  exact mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)

theorem flow_exists (G Q : Graph V) (d : ℕ) :
    ∃ y z, flowAccept G Q d y z = true := by
  by_cases h : ∃ y : LP V, y.Feasible G Q d
  · obtain ⟨y,z,e⟩ := flow_complete h
    exact ⟨y,z,by simp [flowAccept,e]⟩
  rw [can_flow,not_le] at h
  exact ⟨⟨1,0,0,0,0⟩,⟨0,0,0,0⟩,by simp [flowAccept,h]⟩
end ReachabilityPreservers.Network
