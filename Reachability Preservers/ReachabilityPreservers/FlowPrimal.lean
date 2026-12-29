import ReachabilityPreservers.Unrestricted

namespace ReachabilityPreservers.Cert
open Finset Rounding Density
variable {V : Type*} [LinearOrder V] [Fintype V] {G Q : Graph V} {d : ℕ} {x : LP V}

/-- Check the bounded indices of the numerator representation, including
forbidden transitions and shared capacity across time for each pair. -/
def primal (G Q : Graph V) (d : ℕ) (x : LP V) : Bool :=
  decide (0 < x.scale ∧ Q.card*x.scale ≤ 2*(∑ p ∈ Q, x.value p) ∧
    ∀ p ∈ Q, x.value p ≤ x.scale ∧
      (∀ v, x.pos p 0 v = point p.1 (x.value p) v) ∧
      (∀ v, x.pos p d v = point p.2 (x.value p) v) ∧
      (∀ i ∈ range d, (∀ u, (∑ v, x.flux p i (u,v)) = x.pos p i u) ∧
        (∀ v, (∑ u, x.flux p i (u,v)) = x.pos p (i+1) v) ∧
        (∀ u v, 0 < x.flux p i (u,v) → u = v ∨ (u,v) ∈ G)) ∧
      (∀ e ∈ G, e.1 ≠ e.2 → (∑ i ∈ range d, x.flux p i e) ≤ x.cap e))

theorem primal_iff : primal G Q d x = true ↔ x.Feasible G Q d := by
  rw [primal,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c⟩
    refine ⟨a,b,fun p m => ?_⟩
    obtain ⟨e,f,g,y,z⟩ := c p m
    refine ⟨e,funext f,funext g,?_,z⟩
    intro i hi
    obtain ⟨u,v,w⟩ := y i (mem_range.mpr hi)
    exact ⟨u,v,w⟩
  intro a
  refine ⟨a.positive,a.half,fun p m => ?_⟩
  have h := a.flows p m
  refine ⟨h.bound,congrFun h.start,congrFun h.finish,?_,h.load⟩
  intro i hi
  have u := h.move i (mem_range.mp hi)
  exact ⟨u.send,u.receive,u.arcs⟩

theorem can_flow : (∃ y : LP V, y.Feasible G Q d) ↔ Q.card ≤ 2*(closePairs G Q d).card := by
  constructor
  · rintro ⟨y,h⟩
    have z : (∑ p ∈ Q, y.value p) ≤ (closePairs G Q d).card*y.scale := by
      rw [closePairs,card_filter,sum_mul]
      apply sum_le_sum
      intro p hp
      have g := h.flows p hp
      split
      · rw [one_mul]; exact g.bound
      next n =>
        rw [zero_mul]
        by_contra! b
        exact n (prev g le_rfl (by rw [g.finish]; simpa [point]))
    apply Nat.le_of_mul_le_mul_right _ h.positive
    rw [mul_assoc]
    exact h.half.trans (Nat.mul_le_mul_left _ z)
  intro b
  obtain ⟨y,u,_⟩ := Rounding.integral (Subset.refl G) b
  exact ⟨y,u⟩

end ReachabilityPreservers.Cert
