import VFTEmulators.FloodBase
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
variable {hd : 0 < c.d} {p : ℕ}
local notation "N" => Fintype.card (Tape c)
theorem risk.quarter {A : I c → Bag c → Prop} (h : ∀ i, risk hd p (A i)) :
    risk hd (4*p) (fun R => 4*(univ.filter (fun i => ¬A i R)).card ≤ D) := by
  let B := fail hd (fun R => 4*(univ.filter (fun i => ¬A i R)).card ≤ D)
  let U := fun t1 => univ.filter fun i => ¬ A i (draw hd t1)
  have charge : B.card*D ≤ ∑ t1, 4*(U t1).card := by
    have hs := sum_le_sum (s := B) (f := fun _ => D) (g := fun t1 => 4*(U t1).card)
      (fun t1 m => (Nat.le_of_lt ∘ Nat.lt_of_not_ge) (outside (P := fun R => 4*(univ.filter (fun i => ¬A i R)).card ≤ D) (hd := hd) t1 m))
    rw [sum_const,smul_eq_mul] at hs
    exact hs.trans (sum_le_sum_of_subset (subset_univ _))
  have swap : ∑ t1, (U t1).card = ∑ i, (fail hd (A i)).card := by
    simp only [U,fail,card_filter]
    exact sum_comm
  apply Nat.le_of_mul_le_mul_right _ hd
  change D^2*B.card*D ≤ _
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ charge).trans
  rw [← mul_sum,swap,mul_left_comm, mul_sum]
  have hz : ∑ i, D^2*(fail hd (A i)).card ≤ ∑ _i : I c, p*N :=
    sum_le_sum (fun i _ => h i)
  apply (Nat.mul_le_mul_left _ hz).trans
  simp only [sum_const,card_univ,I,Fintype.card_prod,Fintype.card_fin,smul_eq_mul,Spec.d]
  exact le_of_eq (by ring)

end
end VFTEmulators.Overflow
