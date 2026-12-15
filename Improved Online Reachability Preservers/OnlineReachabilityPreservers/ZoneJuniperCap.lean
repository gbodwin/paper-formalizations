import OnlineReachabilityPreservers.ZoneJuniperTrim

/-! A second estimate using only thirteen colors. Transfer the truncated sums from the original paths, charging the vertex loss just once. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.HundredMean
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
  {rows : Fin p → List V} {A : Finset V}

theorem halfCover (M L x : ℕ) (wide : 31*M ≤ 8*L) :
    36*min (50*M) x ≤ 36*min L x + credit M L 13 x := by
  unfold credit
  omega

theorem Frame.fifty (h : Frame rows A n M k) (fail : ¬Result n p k M) :
    36*(∑ i, min (50*M) (p*(marks rows A i).card)) ≤ 28*(p*M) := by
  have wide := River.floor_bound h.hp h.long
  rw [Nat.mul_comm (4*M/p) p] at wide
  have total := sum_le_sum (s := univ) fun i _ => halfCover M _ (p*(marks rows A i).card) wide
  simp only [sum_add_distrib,← mul_sum,Nat.mul_min_mul_left] at total
  have one := h.plain fail
  have two := h.score fail (by decide : 0 < 13)
  rw [mul_assoc] at one
  omega

def capped (d : Fin p → ℕ) (L : ℕ) := ∑ i, min L (p*d i)

theorem transfer (d b : Fin p → ℕ) (le : ∀ i, b i ≤ d i)
    (mass : (∑ i, d i) = M) (share : 29*M ≤ 31*∑ i, b i) (L : ℕ) :
    31*capped d L ≤ 31*capped b L + 2*(p*M) := by
  have fee (i) : min L (p*d i) + p*b i ≤ min L (p*b i) + p*d i := by
    have := Nat.mul_le_mul_left p (le i)
    omega
  have total := sum_le_sum (s:=univ) fun i _ => fee i
  simp only [sum_add_distrib,← mul_sum,mass] at total
  have low := Nat.mul_le_mul_left p share
  rw [mul_left_comm p 29,mul_left_comm p 31] at low
  unfold capped
  omega

def Tail (d : Fin p → ℕ) (M : ℕ) : Prop :=
  159*(p*M) ≤ 160*capped d (100*M) ∨ 17*(p*M) ≤ 20*capped d (50*M)

theorem Frame.done (h : Frame rows A n M k)
    (share : 29*M ≤ 31*∑ i, (marks rows A i).card)
    (mass : (∑ i, (rows i).length) = M) (tail : Tail (fun i => (rows i).length) M) :
    Result n p k M := by
  by_contra fail
  have pay := transfer (fun i => (rows i).length) (fun i => (marks rows A i).card)
    (fun i => (card_le_card inter_subset_left).trans (List.toFinset_card_le _)) mass share
  have pos := Nat.mul_pos h.hp (h.hn.trans_le (by have := h.dense; omega) : 0 < M)
  rcases tail with big|mid
  · have fee := pay (100*M)
    have cap := h.bound fail
    simp only [capped] at big fee
    omega
  have fee := pay (50*M)
  have cap := h.fifty fail
  simp only [capped] at mid fee
  omega

end OnlineReachabilityPreservers.HundredMean
