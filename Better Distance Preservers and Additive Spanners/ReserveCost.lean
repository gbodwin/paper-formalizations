import LiteralScales
namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {a b D e K L T : ℕ}
  {I : ReadyAt G H a b D e L} {P : Ledger V} {W : OrderPlan I} {xs : List (V × V)}

/-- Doubling b in the replacement formula requires exactly 2^14 in the
squared inequality. A factor 128 on the reserve supplies this. -/
theorem reserve_cube {p M R N : ℕ} (hb : 0 < b) (he : 0 < e)
    (count : p*(b^3*reserve b e) ≤ N) (vol : b^3*(b*e) ≤ 64*M)
    (pay : 64*N^2 ≤ R^3*((2*b)^14*e^3)) : p^2 ≤ M*R^3 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2*b)^14*e^3 by positivity)
  calc
    _ = (p*(b^3*reserve b e))^2 * (b^3*(b*e)) := by unfold reserve;ring
    _ ≤ N^2*(64*M) := Nat.mul_le_mul (Nat.pow_le_pow_left count 2) vol
    _ = M*(64*N^2) := by ring
    _ ≤ M*(R^3*((2*b)^14*e^3)) := Nat.mul_le_mul_left _ pay
    _ = _ := by ring

theorem Generated.reserve_cost (run : Generated I W P) (conj : Conjecture.{u} K)
    (hb : 0 < b) (he : 0 < e) :
    ∃ J : SimpleGraph V, J ≤ G ∧
      (J.edgeSet.ncard:ℝ) ≤ (2*K:ℝ)*(1+chargeRatio (Fintype.card V) (2*b) e)*
        (4^a*Fintype.card V) ∧
      ∀ c, ∀ p ∈ P c, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
  classical
  obtain ⟨R,hr,upper,pay⟩ := payment_density (Fintype.card V) (show 0 < 2*b by positivity) he
  have ex (c : V) : ∃ J : SimpleGraph V, J ≤ G ∧
      J.edgeSet.ncard ≤ 2*K*R*(I.region c).card ∧
      ∀ p ∈ P c, J.edist p.1 p.2 ≤ G.edist p.1 p.2 := by
    by_cases hc : c ∈ I.C
    · have cnt := run.unconditional_count hb (by unfold reserve;positivity) c
      exact induced_payment G conj hr _ (P c) (reserve_cube hb he cnt (I.volume c hc) pay)
        (fun p hp => (run.valid c p hp).2)
    exact ⟨⊥,bot_le,by simp,fun p hp => False.elim (hc (run.valid c p hp).1)⟩
  choose J sub size paid using ex
  let A := ⨆ c ∈ I.C, J c
  refine ⟨A,iSup₂_le (fun c _ => sub c),?_,?_⟩
  · have cost : A.edgeSet.ncard ≤ 2*K*R*(4^a*Fintype.card V) := by
      apply (union_bound I.C J).trans
      apply le_trans _ (Nat.mul_le_mul_left (2*K*R) I.mass)
      rw [mul_sum]
      exact sum_le_sum (fun c _ => size c)
    have bound : (A.edgeSet.ncard:ℝ) ≤ 2*K*R*(4^a*Fintype.card V:ℝ) := by exact_mod_cast cost
    exact bound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left upper (by positivity)) (by positivity))
  intro c p hp
  have inc : J c ≤ A := le_iSup₂_of_le c (run.valid c p hp).1 le_rfl
  exact (SimpleGraph.edist_anti inc).trans (paid c p hp)

theorem Checked.cost_reserve (run : Checked I T xs P) (large : allowance b (8*D) 512 ≤ T) (conj : Conjecture.{u} K)
    (hb : 0 < b) (he : 0 < e) :
    ∃ J : SimpleGraph V, J ≤ G ∧
      (J.edgeSet.ncard:ℝ) ≤ (2*K:ℝ)*4^a*Fintype.card V +
        (8*K:ℝ)*4^a*((Fintype.card V:ℝ)^(5/3:ℝ)/((((2*b:ℕ):ℝ)^3)^(14/9:ℝ)*e)) ∧
      (∀ c, ∀ p ∈ P c, J.edist p.1 p.2 = G.edist p.1 p.2) ∧
      ((∀ p, p ∈ xs) → Spans G (H ⊔ J) (2*radiusCost b (8*D)+T)) := by
  obtain ⟨W,h⟩ := run.generated large
  obtain ⟨J,sub,cost,paid⟩ := h.reserve_cost conj hb he
  rw [expand_payment] at cost
  exact ⟨J,sub,cost,fun c p hp => le_antisymm (paid c p hp) (SimpleGraph.edist_anti sub),
    fun done => run.realize done sub paid⟩
end Better.Balls
