import VFTEmulators.FloodSizes
import VFTEmulators.FloodRisk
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

variable (hd : 0 < c.d) (o : Room c)
include o
theorem xFan (i : I c) : (near (x i)).card ≤ 2*ff := by
  have := o.fval;have := o.large;have := xSize i;omega
theorem yFew (i : I c) : (short (y i) (stem i)).card ≤ D := by
  have := yDeck o i;have := space o (by decide : 2 < 20);have := o.group;omega
include hd
theorem risk.cleanLeft (i : I c) : risk hd (32*ff^2*D) (fun R => cleanX R i) := by
  exact (risk.miss hd (homo.long (x i) (near (x i))) (mul_one _)).relax
    (by have := longDeck o (x i) (xFan o i);nlinarith only [this])
theorem risk.cleanRight (i : I c) :
    risk hd (2*(c.h*c.m+4*ff^2)*D+32*ff^2*D) (fun R => cleanY R i) := by
  have h : (stem i).card ≤ 2*ff := by have := stemSize i;omega
  exact ((risk.miss hd (homo.short (y i) (stem i)) (pow_two D).symm).relax
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (yDeck o i)))).both
    ((risk.miss hd (homo.long (y i) (stem i)) (mul_one _)).relax
      (by have := longDeck o (y i) h;nlinarith only [this]))

end
end VFTEmulators.Overflow
