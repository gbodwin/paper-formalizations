import VFTEmulators.FloodScale
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "ff" => c.f
open VFTEmulators.Gadget (Coin legs mix draws agree bonus chooseFaults)

def tall (r₀ : ℕ) := 2^(2^r₀)
theorem square {r₀ : ℕ} (h : 4 ≤ r₀) : r₀^2 ≤ 2^r₀ := by
  induction r₀, h using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ 2];nlinarith
theorem tower {r₀ : ℕ} : r₀ ≤ tall r₀ :=
  (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.le_of_lt Nat.lt_two_pow_self)
theorem logarithm (r₀ : ℕ) :
    1+Nat.log 2 (faults (tall r₀)^59) ≤ 2^(10+r₀) := by
  let t₀ := 2^r₀
  have b : faults (tall r₀) ≤ 2^(7+t₀*5) := by
    rw [pow_add,pow_mul];exact Nat.mul_le_mul_right _ (by decide : 100 ≤ 2^7)
  have a := Nat.pow_le_pow_left b 59
  rw [← pow_mul] at a
  have p : faults (tall r₀)^59 ≠ 0 := by unfold faults tall;positivity
  have h := Nat.log_lt_of_lt_pow p (a.trans_lt
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  rw [pow_add]
  have ht : 0 < t₀ := by unfold t₀;positivity
  unfold t₀ at ht h
  omega

theorem dominates {r₀ C j : ℕ} (big : 40+100*C+2*j ≤ r₀) :
    C*faults (tall r₀)*(1+Nat.log 2 (faults (tall r₀)^59))^j ≤ (tall r₀)^6 := by
  let l := 1+Nat.log 2 (faults (tall r₀)^59)
  have hc : 100*C ≤ 2^r₀ := (show 100*C ≤ r₀ by omega).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have a : 100*C*l^j ≤ tall r₀ := by
    apply (Nat.mul_le_mul hc (Nat.pow_le_pow_left (logarithm r₀) j)).trans
    rw [← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    apply le_trans _ (square (by omega))
    nlinarith only [Nat.mul_le_mul_left r₀ big,big,Nat.zero_le (r₀*C)]
  have h := Nat.mul_le_mul_right ((tall r₀)^5) a
  unfold l at h;unfold faults at h ⊢
  linarith only [h]

end
end VFTEmulators.Overflow
