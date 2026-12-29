import VFTEmulators.FloodSizes
import VFTEmulators.FloodPair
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

theorem risk.avoidY (hd : 0 < D) (o : Room c) (i : I c) :
    risk hd (64*ff^4) (fun R => 0 < count R (cross i) → safeY R i) := by
  have hh : c.h ≤ ff := Nat.le_add_right ..
  have hp : c.p ≤ ff := by have := o.fval;omega
  have hb := (crossBound i).trans (Nat.mul_le_mul hh (Nat.mul_le_mul_right D hp))
  have sd : Disjoint (dirs (cross i)) (dirs (directV i)) := by
    apply sepX
    intro j m
    obtain ⟨_,_,rfl⟩ := mem_image.mp m
    simp [endsX,two,X]
  have sm : Disjoint (dirs (cross i)) (dirs (minor i)) := by
    apply sepX
    intro j m
    obtain ⟨m1,m2⟩ := mem_filter.mp m
    obtain ⟨_,_,k⟩ := mem_biUnion.mp m1
    obtain ⟨_,_,n1⟩ := mem_biUnion.mp k
    obtain ⟨_,_,rfl⟩ := mem_image.mp n1
    exact not_or.mpr ⟨by simp [three,X],m2⟩
  have a := risk.pair (p:=32*ff^4) hd (homo.cross i) (homo.direct i) (pow_two D).symm sd (by
    have h : (directV i).card ≤ ff := card_image_le.trans ((aysz i).le.trans hh)
    apply (Nat.mul_le_mul_right D (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb)
      (Nat.mul_le_mul_left 2 h))).trans
    have hg := huge o
    have hi := Nat.pow_le_pow_right (show 0 < ff by omega) (by decide : 3 ≤ 4)
    nlinarith only [Nat.mul_le_mul_left (D^2) hi,Nat.zero_le (D^2*ff^4)])
  have b := risk.pair (p:=32*ff^4) hd (homo.cross i) (homo.minor i) (mul_one _) sm (by
    have h : (minor i).card ≤ ff*(8*ff*D) := (card_filter_le ..).trans
      ((longBound o _ _).trans (Nat.mul_le_mul_right _ (stemSize i)))
    rw [mul_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hb)
      (Nat.mul_le_mul_left 2 h)).trans_eq (by ring))
  apply ((a.both b).relax (show _ ≤ 64*ff^4 by omega)).map
  exact fun _ e h => ⟨e.1 h,e.2 h⟩

end
end VFTEmulators.Overflow
