import CostRun
namespace Better.Greedy
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {π : Table G} {P : Arcs V} {k r a : ℕ}

/-- Exact upward rounding. In the sparse case the second constraint
follows from the first, and in the dense case conversely. -/
def Best (n p k : ℕ) :=
  0 < k ∧ p ≤ k^3 ∧ p^2 ≤ n*k^3 ∧
    ∀ j : ℕ, 0 < j → p ≤ j^3 → p^2 ≤ n*j^3 → k ≤ j

theorem threshold_iff (n p j : ℕ) (hn : 0 < n) :
    (p ≤ j^3 ∧ p^2 ≤ n*j^3) ↔ (if p ≤ n then p ≤ j^3 else p^2 ≤ n*j^3) := by
  split
  next h =>
    exact ⟨And.left,fun a => ⟨a,by rw [sq]; exact Nat.mul_le_mul h a⟩⟩
  next h =>
    refine ⟨And.right,fun a => ⟨Nat.le_of_mul_le_mul_left ?_ hn,a⟩⟩
    exact (Nat.mul_le_mul_right _ (le_of_not_ge h)).trans (by rwa [← sq])

theorem choose_k (n p : ℕ) (hn : 0 < p → 0 < n) : ∃ k, Best n p k := by
  by_cases hp : 0 < p
  · obtain ⟨e,pos,x,y,_⟩ := threshold (hn hp) hp
    have ok : ∃ k : ℕ, 0 < k ∧ p ≤ k^3 ∧ p^2 ≤ n*k^3 := ⟨e,pos,x,y⟩
    obtain ⟨a,b,c⟩ := Nat.find_spec ok
    exact ⟨_,a,b,c,fun _ j r s => Nat.find_min' ok ⟨j,r,s⟩⟩
  have : p = 0 := by omega
  subst p
  exact ⟨1,by simp [Best];omega⟩

theorem rate (b : Best (Fintype.card V) P.card k) (h : Run π k P H r a) :
    (H.edgeSet.ncard:ℝ) ≤ 18*((Fintype.card V:ℝ)^(2/3:ℝ)*(P.card:ℝ)^(2/3:ℝ) +
        (Fintype.card V:ℝ)*(P.card:ℝ)^(1/3:ℝ)) := by
  by_cases hp : 0 < P.card
  · obtain ⟨q,_⟩ := card_pos.mp hp
    have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨q.1⟩
    obtain ⟨e,pos,x,y,z⟩ := threshold hn hp
    have cmp := b.2.2.2 e pos x y
    have bound : H.edgeSet.ncard ≤ 9*Fintype.card V*k := by
      apply Nat.le_of_mul_le_mul_left _ hp
      exact (h.charge b.2.1 b.2.2.1).trans (by ring_nf;exact le_rfl)
    have cube : (2*H.edgeSet.ncard)^3 ≤ 36^3 * ((Fintype.card V)^2 * P.card^2 +
        (Fintype.card V)^3 * P.card) := by
      calc
        _ ≤ (2*(9*Fintype.card V*e))^3 := Nat.pow_le_pow_left
          (Nat.mul_le_mul_left 2 (bound.trans (Nat.mul_le_mul_left _ cmp))) _
        _ = (18^3*(Fintype.card V)^2)*(Fintype.card V*e^3) := by ring
        _ ≤ _ := (Nat.mul_le_mul_left _ z).trans (by ring_nf; exact le_rfl)
    have rr := upper_rate cube
    rw [Nat.cast_mul,Nat.cast_ofNat] at rr
    linarith only [rr]
  have emp := card_eq_zero.mp (Nat.eq_zero_of_not_pos hp)
  subst P
  have z : H.edgeSet = ∅ := by
    cases h with
    | stop => simp [rest_eq]
    | next active => simp [rest_eq] at active
  rw [z,Set.ncard_empty,Nat.cast_zero]
  positivity

/-- Any fixed table, any admissible choices, any edge order. -/
theorem ten (π : Table G) (P : Arcs V) :
    ∃ k, Best (Fintype.card V) P.card k ∧ (∃ H r a, Run π k P H r a) ∧
    ∀ H r a, Run π k P H r a → Exact G H P ∧ r*k^2 ≤ P.card ∧ a ≤ 2*P.card ∧
      (H.edgeSet.ncard:ℝ) ≤ 18*((Fintype.card V:ℝ)^(2/3:ℝ)*(P.card:ℝ)^(2/3:ℝ) +
        (Fintype.card V:ℝ)*(P.card:ℝ)^(1/3:ℝ)) := by
  have hn (hp : 0 < P.card) : 0 < Fintype.card V := by
    obtain ⟨q,_⟩ := card_pos.mp hp
    exact Fintype.card_pos_iff.mpr ⟨q.1⟩
  obtain ⟨e,b⟩ := choose_k _ _ hn
  refine ⟨e,b,runnable π b.1 P,?_⟩
  intro J t s run
  obtain ⟨exactJ,rounds,tasks⟩ := run.correct
  exact ⟨exactJ,rounds,tasks.trans (Nat.mul_le_mul_left 2 rounds),rate b run⟩
end Better.Greedy
