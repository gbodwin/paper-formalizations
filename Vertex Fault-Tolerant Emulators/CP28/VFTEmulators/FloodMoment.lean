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
variable {hd : 0 < c.d} {p q r : ℕ} {P Q : Bag c → Prop}
local notation "N" => Fintype.card (Tape c)
open Gadget (depth cutCount)
variable {B C : Bag c} {n w₀ : ℕ}

def raw (R B : Bag c) := (B.filter (· ∈ R)).card

theorem weighted (hd : 0 < D) {i : Slot c} (out : i ∉ B) :
    D^(depth i).val * (∑ t1 : Tape c, if Reject.actual hd rank t1 i then
      2^raw (draw hd t1) B else 0) = ∑ t1 : Tape c, 2^raw (draw hd t1) B := by
  let a1 := fun t1 => raw (draw hd t1) B
  let S := univ.image a1
  have law : ∀ k, D^(depth i).val * cutCount (fun t1 => a1 t1 = k ∧ Reject.actual hd rank t1 i) =
      cutCount (fun t1 => a1 t1 = k) := by
    intro k
    apply Reject.slice hd rank i (fun t1 => a1 t1 = k)
    intro t1 t2 e
    have eq : a1 t1 = a1 t2 := by
      apply congrArg Finset.card
      apply filter_congr
      intro j mj
      exact (memDraw t1 j).trans ((e j (by rintro rfl;contradiction)).trans (memDraw t2 j).symm)
    rw [eq]
  have all : ∀ t1 ∈ (univ : Finset (Tape c)), a1 t1 ∈ S :=
    fun t1 m => mem_image_of_mem _ m
  rw [← sum_fiberwise_of_maps_to all, ← sum_fiberwise_of_maps_to all (fun t1 => 2^a1 t1),mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← sum_filter,filter_filter]
  have const : ∀ (T : Finset (Tape c)), (∀ t1 ∈ T, a1 t1 = k) →
      ∑ t1 ∈ T, 2^a1 t1 = T.card*2^k := by
    intro T h1
    rw [sum_congr rfl (g := fun _ => (2:ℕ)^k) (fun t1 m => by rw [h1 t1 m]),sum_const,smul_eq_mul]
  change D^(depth i).val * (∑ t1 ∈ univ.filter (fun t1 => a1 t1 = k ∧ Reject.actual hd rank t1 i), 2^a1 t1) = _
  rw [const _ (fun _ m => (mem_filter.mp m).2.1),const _ (fun _ m => (mem_filter.mp m).2),← mul_assoc]
  have h := congrArg (· * 2^k) (law k)
  unfold cutCount at h
  convert h using 1 <;> congr 5

theorem moment (hd : 0 < D) (h : homo B n) :
    n^B.card * (∑ t1 : Tape c, 2^raw (draw hd t1) B) = (n+1)^B.card*N := by
  induction B using Finset.induction_on with
  | empty => simp [raw]
  | @insert i B out ih =>
    have step := weighted hd out
    rw [h _ (mem_insert_self ..)] at step
    have inc : ∀ t1 : Tape c, (2:ℕ)^raw (draw hd t1) (insert i B) =
        2^raw (draw hd t1) B + if Reject.actual hd rank t1 i then 2^raw (draw hd t1) B else 0 := by
      intro t1
      unfold raw
      rw [filter_insert]
      have a : i ∉ B.filter (· ∈ draw hd t1) := fun m => out (mem_filter.mp m).1
      by_cases hi : i ∈ draw hd t1
      · rw [ite_eq_left hi,ite_eq_left ((memDraw _ _).mp hi),card_insert_of_notMem a,pow_succ,mul_two]
      rw [ite_eq_right hi,ite_eq_right (mt (memDraw _ _).mpr hi),add_zero]
    have b := ih (fun j mj => h j (mem_insert_of_mem mj))
    simp_rw [inc]
    rw [sum_add_distrib,card_insert_of_notMem out,pow_succ,pow_succ,mul_assoc,mul_add,step,
      ← add_one_mul,mul_comm (n+1),← mul_assoc,b]
    ring

end
end VFTEmulators.Overflow
