import VFTEmulators.FloodRate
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

theorem expBound {n p j : ℕ} (hn : 0 < n) (hj : j ≤ 2*p*n) :
    (n+1)^j ≤ 2^(6*p)*n^j := by
  have a := Reject.constant (n := n+1) (by omega)
  rw [Nat.add_sub_cancel] at a
  have b := Nat.pow_le_pow_left a p
  rw [mul_pow,← pow_mul,← pow_mul, show (64:ℕ) = 2^6 by decide, ← pow_mul] at b
  let k := 2*(n+1)*p
  have l : j ≤ k := by unfold k;nlinarith
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := k-j) hn)
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le l]
  apply le_trans _ b
  change _ ≤ (n+1)^k
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) (k-j))).trans
  rw [← pow_add,Nat.add_sub_of_le l]
theorem outer (o : Room c) : D^2 ≤ 2^c.p := by
  let t₀ := c.p/1024
  have hp : c.p ≤ 1024*2^t₀ := by
    have h : c.p ≤ 1024*(t₀+1) := by unfold t₀;omega
    exact h.trans (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := t₀)))
  have hf : ff ≤ 2^(17+t₀) := by rw [pow_add,o.fval];omega
  apply (Nat.pow_le_pow_left o.du 2).trans
  rw [← pow_mul]
  apply (Nat.pow_le_pow_left hf _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have := o.large;unfold t₀;omega

end
end VFTEmulators.Overflow
