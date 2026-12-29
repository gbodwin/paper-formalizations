import VFTEmulators.FloodSets
namespace VFTEmulators.Overflow
open Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 800000
open Node
variable {c : Spec}
local notation "V" => Node c
local notation "D" => c.d
local notation "F" => c.f

structure Room (c : Spec) : Prop where
  fval : c.f = 100*c.p
  large : 2^40 ≤ c.p
  dl : c.f^20 ≤ c.d
  du : c.d ≤ c.f^21
  ag : c.g*c.h ≤ c.p
  group : 2^30*(c.h*c.m) ≤ c.d
  width : c.m ≤ c.d
  hp : 0 < c.h
variable (o : Room c)
include o
theorem huge : 2^40 ≤ F := by have := o.fval;have := o.large;omega
theorem posD : 2 ≤ D := by
  have := huge o
  have m := Nat.pow_le_pow_right (by omega : 0 < F) (by decide : 1 ≤ 20)
  rw [pow_one] at m
  have := o.dl;omega
theorem space {i : ℕ} (hi : i < 20) : 2^40 * F^i ≤ D := by
  have h := huge o
  apply le_trans _ o.dl
  apply le_trans (Nat.mul_le_mul_right _ h)
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by omega) hi
theorem roomy : 2^40 * F ≤ D := by simpa using space o (by decide : 1 < 20)
theorem hubSize : (hubs c).card ≤ 2*F := by
  have a := card_union_le (Ws c) (As c)
  have b := card_union_le (Ws c ∪ As c) (Rs c)
  have n := card_union_le (Ws c ∪ As c ∪ Rs c) {u,v,z}
  have h : ({u,v,z} : Finset V).card = 3 := by simp
  rw [h] at n
  rw [wsz,asz] at a
  rw [rsz] at b
  have := o.ag;have := o.large; have := o.fval
  unfold hubs Spec.f at *;omega
theorem degrees (b : V) : (near b).card ≤ 2*D := by
  have := o.fval;have := o.ag;have := o.width;have := roomy o;have := huge o
  have av := card_union_le (As c) (Rs c)
  have bv := card_union_le (As c ∪ Rs c) (Y c)
  rw [asz,rsz] at av
  rw [ysz] at bv
  cases b <;> unfold near
  all_goals try apply (card_insert_le ..).trans
  all_goals try apply le_trans (card_union_le ..)
  all_goals try apply le_trans (Nat.add_le_add_right (card_union_le ..) _)
  all_goals simp only [xsz,ysz,asz,wsz,tysz,aysz,yasz,trsz,card_singleton,card_empty]
  all_goals try simp
  all_goals unfold Spec.f at *; omega
theorem smallDegree (b : V) (h : b ∉ hubs c) : (near b).card ≤ 2*F := by
  have := o.fval;have := o.large
  cases b <;> simp [hubs,Ws,As,Rs] at h <;> unfold near
  all_goals try apply (card_insert_le ..).trans
  all_goals try apply le_trans (card_union_le ..)
  all_goals try apply le_trans (Nat.add_le_add_right (card_union_le ..) _)
  all_goals simp <;> unfold Spec.f at * <;> omega

end
end VFTEmulators.Overflow
