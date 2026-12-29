import VFTEmulators.FloodBudget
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

def faults (s : ℕ) := 100*s^5
def family (s m : ℕ) : Spec :=
  ⟨s^3,m,s,s^5,faults s-s,
   faults s^59-(3+2*(s^3*m)+s^5+s^3*s+(faults s-s)+(s^3*m)*(faults s-s))⟩
def width (s : ℕ) := 100^20*s^97
theorem base (s : ℕ) : s^3*width s = faults s^20 := by
  unfold width faults;ring
variable {s m : ℕ} (large : 2^40 ≤ s)
include large
theorem fsize : (family s m).f = faults s := by
  have h := Nat.pow_le_pow_right (show 0 < s by omega) (by decide : 1 ≤ 5)
  rw [pow_one] at h
  change s+(faults s-s) = _
  unfold faults;omega
theorem largeF : 2^40 ≤ faults s := by
  have h := Nat.pow_le_pow_right (show 0 < s by omega) (by decide : 1 ≤ 5)
  rw [pow_one] at h;unfold faults;omega
theorem room (lo : faults s^20 ≤ s^3*m) (hi : s^3*m ≤ faults s^21) : Room (family s m) := by
  have ps : 0 < s := by omega
  have h := Nat.pow_le_pow_right ps (by decide : 1 ≤ 5)
  rw [pow_one] at h
  have b : 2^30*s ≤ s^3 := by
    rw [pow_succ];apply Nat.mul_le_mul_right
    have j := Nat.pow_le_pow_right ps (by decide : 1 ≤ 2)
    rw [pow_one] at j;exact (show 2^30 ≤ s by omega).trans j
  constructor
  · rw [fsize large];rfl
  · change 2^40 ≤ s^5;omega
  · rw [fsize large];exact lo
  · rw [fsize large];exact hi
  · change s^3*s ≤ s^5;rw [← pow_succ];exact Nat.pow_le_pow_right ps (by decide)
  · change 2^30*(s*m) ≤ s^3*m
    rw [← mul_assoc];exact Nat.mul_le_mul_right m b
  · exact Nat.le_mul_of_pos_left m (Nat.pow_pos ps)
  · exact ps

theorem fits (lo : faults s^20 ≤ s^3*m) (hi : s^3*m ≤ faults s^21) :
    Fintype.card (Node (family s m)) = faults s^59 := by
  have o := room large lo hi
  let a₀ := family s m
  have hf : a₀.f = faults s := fsize large
  have pf : 0 < a₀.f := lt_of_lt_of_le (by decide : 0 < 2^40) (huge o)
  have hq : a₀.q ≤ a₀.f := Nat.le_add_left ..
  have b : a₀.d*a₀.q ≤ a₀.f^22 := by
    rw [show 22=21+1 by decide,pow_succ]
    exact Nat.mul_le_mul o.du hq
  have k : 3+2*a₀.d+a₀.p+a₀.g*a₀.h+a₀.q+a₀.d*a₀.q ≤ a₀.f^59 := by
    have g : 2^40*a₀.f^22 ≤ a₀.f^59 := by
      apply (Nat.mul_le_mul_right _ (huge o)).trans
      rw [← pow_succ']; exact Nat.pow_le_pow_right pf (by decide)
    have z1 : a₀.d ≤ a₀.f^22 := o.du.trans (Nat.pow_le_pow_right pf (by decide))
    have f1 : a₀.f ≤ a₀.f^22 := by simpa using Nat.pow_le_pow_right pf (by decide : 1 ≤ 22)
    have ag : a₀.g*a₀.h ≤ a₀.p := o.ag
    have f2 : a₀.f = 100*a₀.p := o.fval
    omega
  rw [hf] at k
  rw [order]
  exact Nat.add_sub_of_le k
theorem baseRoom : Room (family s (width s)) := by
  apply room large (base _).ge
  rw [base]
  have := largeF large
  exact Nat.pow_le_pow_right (by omega) (by decide)

end
end VFTEmulators.Overflow
