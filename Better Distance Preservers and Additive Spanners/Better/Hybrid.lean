import Better.Intervals

namespace Better.Balls
open Finset

/-- Test a particular proposed repair. Hubs are free up to the stated
cap. Every remaining demand must be paid at least once, either by full
path length or by a normalized full-volume group allowance. -/
def HybridFails {V : Type} [Fintype V] (G : SimpleGraph V)
    (P : Finset (V × V)) (K E a : ℕ) : Prop :=
  ∀ (S : Finset V) (R : Finset (V × V)), S.card ≤ K*E →
    (∀ q ∈ P, q ∉ R → ∃ z ∈ S, Via G z q.1 q.2) →
    ∀ (ι : Type) (I : Finset ι) (d c : ι → ℕ),
      (∀ i ∈ I, d i ≤ P.card) →
      R.card ≤ ∑ i ∈ I, d i →
      (∀ i ∈ I, a*d i ≤ c i ∨ Booked (Fintype.card V) (d i) (c i)) →
      K*E*Fintype.card V < ∑ i ∈ I, c i

theorem hybrid_cost {t K r s : ℕ} (big : 3*K < t) (cap : s ≤ K*t^2)
    (total : t^10 ≤ r+s*(t^7+1)) :
    K*t^2*t^14 < t^7*r := by
  have pos : 0 < t := by omega
  have share : s*(t^7+1) ≤ 2*K*t^9 := by
    have tp : 0 < t^7 := by positivity
    exact (Nat.mul_le_mul cap (show t^7+1 ≤ 2*t^7 by omega)).trans
      (by ring_nf; exact le_rfl)
  have g : 3*K*t^9 < t^10 :=
    (Nat.mul_lt_mul_of_pos_right big (show 0 < t^9 by positivity)).trans_eq (by ring)
  have left : K*t^9 < r := by
    rw [mul_assoc] at g share
    omega
  exact lt_of_eq_of_lt (show K*t^2*t^14 = t^7*(K*t^9) by ring)
    (Nat.mul_lt_mul_of_pos_left left (by positivity))

theorem hybrid_family {L K t : ℕ} (big : 3*K < t) (sep : L < t) (ht : 2 ≤ t) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (P : Finset (V × V)),
      Fintype.card V = t^14 ∧ P.card = t^10 ∧
      BalancedInput L (t^27) (t^2) (2*t^3) (Fintype.card V) P.card ∧
      (∀ q ∈ P, G.edist q.1 q.2 = ↑(t^7 : ℕ)) ∧
      G.edgeSet.ncard ≤ Fintype.card V ∧ HybridFails G P K (t^2) (t^7) := by
  let l := t^14-1
  have pos : 0 < t := by omega
  have sz : l+1 = t^14 := Nat.sub_add_cancel (show 0 < t^14 by positivity)
  have room : t^10+t^7 ≤ l+1 := by
    calc
      _ ≤ 2*t^10 := by have := Nat.pow_le_pow_right pos (by decide : 7 ≤ 10); omega
      _ ≤ t*t^10 := Nat.mul_le_mul_right _ ht
      _ = t^11 := by ring
      _ ≤ _ := by rw [sz]; exact Nat.pow_le_pow_right pos (by decide)
  obtain ⟨P,p,span⟩ := Intervals.shifted _ _ _ (by positivity : 0 < t^7) room
  have m : Fintype.card (Intervals.Vertex l) = t^14 := by
    unfold Intervals.Vertex Layers.Point
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one,sz]
  refine ⟨Intervals.Vertex l,inferInstance,Intervals.path l,P,m,p,?_,
    fun q h => (span q h).2,Intervals.path_size l,?_⟩
  · rw [m,p]
    exact saturated sep
  intro S R cap hit ι I d c small cover charge
  have total := Intervals.intercept P R S span hit
  rw [p] at total small
  rw [m] at charge ⊢
  calc
    _ < t^7*R.card := hybrid_cost big cap total
    _ ≤ t^7*(∑ i ∈ I, d i) := Nat.mul_le_mul_left _ cover
    _ = ∑ i ∈ I, t^7*d i := mul_sum _ _ _
    _ ≤ _ := sum_le_sum fun i hi =>
      (charge i hi).elim id (price_per_group (small i hi))

end Better.Balls
