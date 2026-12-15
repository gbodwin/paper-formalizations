import OnlineReachabilityPreservers.CrestSample

/-! A harmonic profile forces a logarithmic loss for equal prefixes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crest
open Finset
variable {p q h : ℕ}

def height (p : ℕ) (i : Fin p) := p/(i.val+1)

theorem available (i : Fin p) : 0 < height p i ∧ height p i ≤ p :=
  ⟨Nat.div_pos (Nat.succ_le_of_lt i.isLt) (Nat.succ_pos _),Nat.div_le_self ..⟩

theorem envelope (e : Fin q → Fin p) (inj : Function.Injective e)
    (high : ∀ j, h ≤ height p (e j)) : q*h ≤ p := by
  by_cases zero : h = 0
  · simp [zero]
  have bound : (univ : Finset (Fin q)).card ≤ (range (p/h)).card := by
    apply card_le_card_of_injOn (fun j => (e j).val) _ ((Fin.val_injective.comp inj).injOn)
    intro j _
    apply mem_range.mpr
    apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero zero)).mpr
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp (high j)
  rw [card_univ,Fintype.card_fin,card_range] at bound
  exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero zero)).mp bound

theorem twice (p : ℕ) :
    2*(∑ i ∈ range p, p/(i+1)) + p ≤ ∑ i ∈ range (p*2), (p*2)/(i+1) := by
  rw [show p*2 = p+p by omega,sum_range_add,mul_sum]
  apply Nat.add_le_add
  · apply sum_le_sum
    intro i _
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self p (i+1))).trans (by omega)
  calc
    p = ∑ _i ∈ range p, 1 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      have := mem_range.mp hi
      exact Nat.div_pos (by omega) (by omega)

theorem harmonic (d : ℕ) :
    (d+2)*2^d ≤ 2*∑ i, height (2^d) i := by
  simp only [height,Fin.sum_univ_eq_sum_range (fun i => 2^d/(i+1))]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    have sum := twice (2^d)
    rw [show (d+1+2)*(2^d*2) = 2*((d+2)*2^d + 2^d) by ring]
    omega

end OnlineReachabilityPreservers.Crest
