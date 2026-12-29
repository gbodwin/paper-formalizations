import PrintedGain

namespace Better.Balls
open Finset
universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {a b D E K F Q Z : ℕ}
  {I : Initial G H a b D E K F Q Z} {P : Ledger V} {W : OrderPlan I}

/-- No capacity policy or relation among n, b and E is used. -/
theorem Generated.unconditional_count (run : Generated I W P) (hb : 0 < b) (hz : 0 < Z)
    (c : V) : (P c).card*(b^3*Z) ≤ Fintype.card V := by
  classical
  suffices (P c).card*(b^3*Z) ≤ (I.score P c).card from this.trans (card_le_univ _)
  induction run with
  | empty => simp
  | @buy P x y n prev t _ _ _ _ fail ih =>
    by_cases hit : ∃ q ∈ t.Q, q.center = c
    · obtain ⟨q,hq,rfl⟩ := hit
      have one : t.tickets q.center ⊆ {(t.w.atV q.a,t.w.atV q.b)} := by
        intro p hp
        obtain ⟨u,hu,eq,rfl⟩ := (t.has_ticket _ _).mp hp
        rw [t.inject hu hq eq]
        exact mem_singleton_self _
      have count : (t.buy P q.center).card ≤ (P q.center).card+1 :=
        (card_union_le _ _).trans (Nat.add_le_add_left ((card_le_card one).trans (by simp)) _)
      have gain := t.gain hb hz hq fail
      unfold quota at gain
      rw [← Nat.add_mul] at gain
      have inc := Nat.le_of_mul_le_mul_right gain
        (show 0 < multiplicity D by unfold multiplicity;omega)
      apply (Nat.mul_le_mul_right _ count).trans
      rw [add_mul,one_mul]
      exact (Nat.add_le_add_right ih _).trans inc
    have sub : t.buy P c ⊆ P c := by
      intro p hp
      rcases (t.bought _ _ _).mp hp with m|m
      · exact m
      obtain ⟨q,hq,eq,_⟩ := (t.has_ticket _ _).mp m
      exact False.elim (hit ⟨q,hq,eq⟩)
    exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans
      (ih.trans (card_le_card (I.score_mono c (t.buy_mono P))))

noncomputable def chargeRatio (N b E : ℕ) : ℝ :=
  4*(N:ℝ)^(2/3:ℝ) / (((b:ℝ)^3)^(14/9:ℝ)*E)

theorem payment_density (N : ℕ) (hb : 0 < b) (he : 0 < E) :
    ∃ R : ℕ, 0 < R ∧ (R:ℝ) ≤ 1 + chargeRatio N b E ∧
      64*N^2 ≤ R^3*(b^14*E^3) := by
  let r := chargeRatio N b E
  let R := ⌊r⌋₊+1
  have rn : 0 ≤ r := by unfold r chargeRatio;positivity
  have up : (R:ℝ) ≤ 1+r := by unfold R;push_cast;linarith [Nat.floor_le rn]
  refine ⟨R,Nat.succ_pos _,up,?_⟩
  have low : r ≤ (R:ℝ) := by unfold R;push_cast;exact (Nat.lt_floor_add_one r).le
  unfold r chargeRatio at low
  have v := (div_le_iff₀ (by positivity : 0 < ((b:ℝ)^3)^(14/9:ℝ)*E)).mp low
  have u := pow_le_pow_left₀ (by positivity) v 3
  have power : (((b:ℝ)^3)^(14/9:ℝ))^3 = (b:ℝ)^14 := by
    rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_natCast_mul (by positivity)]
    norm_num
  rw [mul_pow,two_thirds (by positivity),mul_pow,mul_pow,power] at u
  norm_num at u
  exact_mod_cast u

theorem ticket_cube {p M R N : ℕ} (hb : 0 < b) (he : 0 < E)
    (count : p*(b^3*(b^2*E)) ≤ N) (vol : b^3*(b*E) ≤ 64*M)
    (pay : 64*N^2 ≤ R^3*(b^14*E^3)) : p^2 ≤ M*R^3 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b^14*E^3 by positivity)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 64)
  calc
    _ = (p*(b^3*(b^2*E)))^2 * (b^3*(b*E))*64 := by ring
    _ ≤ N^2*(64*M)*64 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left count 2) vol)
    _ = 64*M*(64*N^2) := by ring
    _ ≤ 64*M*(R^3*(b^14*E^3)) := Nat.mul_le_mul_left _ pay
    _ = _ := by ring
end Better.Balls
