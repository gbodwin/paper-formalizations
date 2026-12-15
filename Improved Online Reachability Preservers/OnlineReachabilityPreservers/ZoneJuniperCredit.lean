import OnlineReachabilityPreservers.ZoneJuniperColors

/-! Combine the uncolored test and two choices of the number of colors. A row participates in a colored test only when its guaranteed contribution covers its own lower length charge. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.HundredMean
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
  {rows : Fin p → List V} {A : Finset V}

def credit (M L r x : ℕ) := 36*min (r*L) x - 10*r*M

theorem cover (M L x : ℕ) (wide : 31*M ≤ 8*L) :
    1800*min (100*M) x ≤ 1800*min L x + 50*credit M L 13 x + 27*credit M L 26 x := by
  unfold credit
  omega

theorem Frame.score (h : Frame rows A n M k) (fail : ¬Result n p k M)
    {r : ℕ} (pos : 0 < r) :
    (∑ i, credit M (p*(4*M/p)) r (p*(marks rows A i).card)) ≤ 10*(p*M) := by
  let cost (i) := 36*p*min (r*(4*M/p)) (marks rows A i).card
  let B := univ.filter fun i => 10*r*M ≤ cost i
  have subset : (∑ i ∈ B, credit M (p*(4*M/p)) r (p*(marks rows A i).card)) =
      ∑ i, credit M (p*(4*M/p)) r (p*(marks rows A i).card) := by
    apply sum_subset (subset_univ _)
    intro i hi no
    have noPay : ¬ 10*r*M ≤ cost i := fun e => no (mem_filter.mpr ⟨hi,e⟩)
    unfold credit
    rw [mul_left_comm r p,Nat.mul_min_mul_left,← mul_assoc]
    exact Nat.sub_eq_zero_of_le (le_of_not_ge noPay)
  have eq (i) (hi : i ∈ B) :
      credit M (p*(4*M/p)) r (p*(marks rows A i).card) + 10*r*M = cost i := by
    unfold credit
    rw [mul_left_comm r p,Nat.mul_min_mul_left,← mul_assoc]
    exact Nat.sub_add_cancel (mem_filter.mp hi).2
  have sum := sum_congr rfl eq
  simp only [sum_add_distrib,subset,sum_const,smul_eq_mul,cost,← mul_sum] at sum
  have pay := h.colored fail B pos
  rw [Nat.mul_comm B.card] at sum
  omega

theorem Frame.bound (h : Frame rows A n M k) (fail : ¬Result n p k M) :
    1800*(∑ i, min (100*M) (p*(marks rows A i).card)) ≤ 1670*(p*M) := by
  have wide := River.floor_bound h.hp h.long
  rw [Nat.mul_comm (4*M/p) p] at wide
  have total := sum_le_sum (s := univ) fun i _ => cover M _ (p*(marks rows A i).card) wide
  simp only [sum_add_distrib,← mul_sum,Nat.mul_min_mul_left] at total
  have one := h.plain fail
  have two := h.score fail (by decide : 0 < 13)
  have three := h.score fail (by decide : 0 < 26)
  rw [mul_assoc] at one
  omega

end OnlineReachabilityPreservers.HundredMean
