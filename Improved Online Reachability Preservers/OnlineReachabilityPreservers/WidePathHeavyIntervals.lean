import OnlineReachabilityPreservers.WidePathHeavyDrop
import OnlineReachabilityPreservers.WidePathHeavyRate

/-! Count only closed path intervals entirely above the vertex range. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Above
open Finset
open scoped Classical
variable {n p k q s j : ℕ}

def Interval (n k j : ℕ) : Prop :=
  ∀ v t : ℕ, 257*n ≤ 256*v → 32*v ≤ 33*n → 2^j ≤ t → t ≤ 2^(j+1) → At v t k

noncomputable def scales (n p k : ℕ) :=
  (range (4*p)).filter fun j => 2*n < 2^j ∧ 2^(j+1) ≤ 4*p ∧ Interval n k j

theorem mem : j ∈ scales n p k ↔ 2*n < 2^j ∧ 2^(j+1) ≤ 4*p ∧ Interval n k j := by
  simp only [scales,mem_filter,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨by have := Nat.lt_two_pow_self (n:=j+1);omega,h⟩⟩

theorem mono (le : q ≤ p) : scales n q k ⊆ scales n p k := by
  intro i hi
  obtain ⟨h,u,ok⟩ := mem.mp hi
  exact mem.mpr ⟨h,by omega,ok⟩

theorem step (big : 2*n < p) (ok : Box n p k) :
    (scales n (p/2) k).card + 1 ≤ (scales n p k).card := by
  let j := Nat.log 2 p + 1
  have low : p < 2^j := Nat.lt_pow_succ_log_self (by decide) _
  have high : 2^j ≤ 2*p := by
    rw [show j = Nat.log 2 p + 1 from rfl,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have upper : 2^(j+1) ≤ 4*p := by rw [pow_succ];omega
  have mark : j ∈ scales n p k :=
    mem.mpr ⟨by omega,upper,fun v t hv limit lo hi => ok v t hv limit (by omega) (hi.trans upper)⟩
  have fresh : j ∉ scales n (p/2) k := by
    intro h
    have small := (mem.mp h).2.1
    rw [pow_succ] at small
    omega
  have sub := insert_subset mark (mono (n:=n) (k:=k) (show p/2 ≤ p by omega))
  simpa only [card_insert_of_notMem fresh] using card_le_card sub

theorem small {C M : ℕ} (cap : p ≤ 2^(532*s)) (low : M ≤ 160*p) (hc : 56 ≤ C) :
    M^7 ≤ 2^(C+2824*s+6*(scales n p k).card)*p^2 := by
  calc
    _ ≤ (2^8*p)^7 := Nat.pow_le_pow_left (by norm_num;omega) _
    _ = (2^56*p^5)*p^2 := by rw [mul_pow,← pow_mul];ring
    _ ≤ (2^56*(2^(532*s))^5)*p^2 := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _))
    _ ≤ _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

end OnlineReachabilityPreservers.Above
