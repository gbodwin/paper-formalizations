import VFTEmulators.FloodMoment
import VFTEmulators.FloodPower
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
variable {hd : 0 < c.d} {p q r : ℕ} {P Q : Bag c → Prop}
local notation "N" => Fintype.card (Tape c)
open Gadget (depth cutCount)
variable {B C : Bag c} {n w₀ : ℕ}

theorem risk.rawBound (hd : 0 < D) (o : Room c) (hn : 0 < n)
    (h : homo B n) (small : B.card ≤ 2*c.p*n) :
    risk hd 1 (fun R => raw R B ≤ 7*c.p) := by
  let U := fail hd (fun R => raw R B ≤ 7*c.p)
  have high : ∑ _t ∈ U, (2:ℕ)^(7*c.p) ≤ ∑ t1 : Tape c, 2^raw (draw hd t1) B := by
    apply le_trans _ (sum_le_sum_of_subset (subset_univ U))
    apply sum_le_sum
    intro t1 m
    have a := outside (hd := hd) (P := fun R => raw R B ≤ 7*c.p) t1 m
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (Nat.lt_of_not_ge a))
  rw [sum_const,smul_eq_mul,mul_comm] at high
  have s := Nat.mul_le_mul_right N (expBound hn small)
  rw [← moment hd h,mul_assoc, mul_left_comm] at s
  have b := Nat.le_of_mul_le_mul_left s (Nat.pow_pos hn)
  have e := high.trans b
  rw [show 7*c.p = 6*c.p+c.p by omega,pow_add,mul_assoc] at e
  unfold risk;rw [one_mul]
  exact (Nat.mul_le_mul_right _ (outer o)).trans (Nat.le_of_mul_le_mul_left e (by positivity))

theorem combineRaw (B R : Bag c) : count R B ≤ raw R B + raw R (B.image revQ) := by
  have sub : B.filter (opened R) ⊆ B.filter (· ∈ R) ∪ B.filter (fun i => revQ i ∈ R) := by
    intro i m;simp [opened] at m ⊢;tauto
  apply ((card_le_card sub).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  rw [← card_image_of_injective _ revInv.injective]
  apply card_le_card
  intro i m
  obtain ⟨j,mj,rfl⟩ := mem_image.mp m
  exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp mj).1,(mem_filter.mp mj).2⟩

theorem risk.low (hd : 0 < D) (o : Room c) (hn : 0 < n)
    (h : homo B n) (small : B.card ≤ 2*c.p*n) :
    risk hd 2 (fun R => count R B ≤ 15*c.p) := by
  apply ((rawBound hd o hn h small).both (rawBound hd o hn h.rev (card_image_le.trans small))).map
  rintro R ⟨h1,h2⟩
  have := combineRaw B R
  omega

end
end VFTEmulators.Overflow
