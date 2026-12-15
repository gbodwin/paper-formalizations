import OnlineReachabilityPreservers.ZoneMulberryBand

/-! Maximize the linear bound over row subsets independently at each scale. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Mulberry
open Finset HundredMean
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r S T : ℕ} {rows : Fin p → List (Fin n)} {B : Finset (Fin p)}

def gain (M L r x : ℕ) := 512*min (r*L) x - 155*r*M

theorem Bad.envelope (h : Bad rows k M) (pr : 0 < r) :
    (∑ i, gain M (p*(4*M/p)) r (p*(rows i).length)) ≤ 145*(p*M) := by
  let g (i) := gain M (p*(4*M/p)) r (p*(rows i).length)
  let B := univ.filter fun i => 0 < g i
  have sub : (∑ i ∈ B, g i) = ∑ i, g i :=
    sum_subset (subset_univ B) fun i hi off =>
      Nat.eq_zero_of_not_pos (fun m => off (mem_filter.mpr ⟨hi,m⟩))
  have eq (i) (m : i ∈ B) :
      g i + 155*r*M = 512*p*min (r*(4*M/p)) (rows i).length := by
    have pos : 0 < g i := (mem_filter.mp m).2
    unfold g gain at *
    rw [mul_assoc 512,← Nat.mul_min_mul_left p,mul_left_comm p r]
    omega
  have sum := sum_congr rfl eq
  rw [sum_add_distrib,sub,sum_const,smul_eq_mul,← mul_sum] at sum
  obtain ⟨le,v,loss,fee,_⟩ := h.select B pr
  have bill := colored h.pos le loss fee
  unfold bandMass at bill
  change (∑ i, g i) ≤ _
  nlinarith only [sum,bill]

theorem Bad.short (h : Bad rows k M) :
    500*(∑ i, min (p*(4*M/p)) (p*(rows i).length)) ≤ 259*(p*M) := by
  obtain ⟨le,v,loss,_,fee⟩ := h.select univ (by decide : 0 < 1)
  have bill := plain h.pos le loss (fee rfl)
  simp only [bandMass,one_mul] at bill
  simpa only [Nat.mul_min_mul_left,← mul_sum] using bill

theorem cover (M L x : ℕ) (wide : 31*M ≤ 8*L) :
    102400*min (128*M) x ≤ 102400*min L x +
      193*gain M L 12 x + 141*gain M L 34 x := by
  unfold gain
  omega

def Tail (d : Fin p → ℕ) (M : ℕ) := 127*(p*M) ≤ 128*capped d (128*M)

theorem Bad.noTail (h : Bad rows k M) (tail : Tail (fun i => (rows i).length) M) : False := by
  have wide := River.floor_bound h.hp h.long
  rw [Nat.mul_comm (4*M/p) p] at wide
  have sum := sum_le_sum (s:=univ) fun i _ => cover M _ (p*(rows i).length) wide
  simp only [sum_add_distrib,← mul_sum] at sum
  simp only [Tail,capped] at tail
  have := h.short
  have := h.envelope (by decide : 0 < 12)
  have := h.envelope (by decide : 0 < 34)
  have := h.pos
  omega

end OnlineReachabilityPreservers.Mulberry
