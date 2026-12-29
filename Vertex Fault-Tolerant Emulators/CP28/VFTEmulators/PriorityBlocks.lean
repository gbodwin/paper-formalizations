import VFTEmulators.PriorityTail
namespace VFTEmulators.Online.Priority
open Finset Node Job _root_.VFTEmulators.Online.Min
noncomputable section
variable {m d A s : ℕ}

open scoped Classical in
def pass (m d A : ℕ) := univ.filter fun w : Experiment m d =>
  (plan m).Good (ledger w.1 w.2) A

theorem local_cap (hd : 4 ≤ d) (hm : 0 < m) (small : 2*A ≤ m) :
    4*(pass m d A).card ≤ 3*Fintype.card (Experiment m d) := by
  classical
  have h := (Nat.mul_le_mul_left _ (card_le_card (Min.sub (m := m) (A := A) (d := d)))).trans
    (reverse_tail (by omega) hm small)
  have e : (pass m d A).card + (failures m d A).card = Fintype.card (Experiment m d) := by
    exact (card_filter_add_card_filter_not (s := univ)
      (fun w : Experiment m d => (plan m).Good (ledger w.1 w.2) A)).trans card_univ
  have p := exact_law m d A
  have l : 4*(goodTapes m d A).card ≤ 2*Fintype.card (Tape m d) :=
    (Nat.mul_le_mul_right _ (show 4 ≤ d^2 by nlinarith)).trans h
  have l' : 4*(Fintype.card (Order m)*(goodTapes m d A).card) ≤
      2*Fintype.card (Experiment m d) := by
    rw [Fintype.card_prod,mul_left_comm,mul_left_comm 2]
    exact Nat.mul_le_mul_left _ l
  omega

open scoped Classical in
def allPass (s m d A : ℕ) :=
  univ.filter fun w : Fin s → Experiment m d =>
    ∀ j, (plan m).Good (ledger (w j).1 (w j).2) A

theorem independent (s m d A : ℕ) : (allPass s m d A).card = (pass m d A).card^s := by
  classical
  let E : ↥(allPass s m d A) ≃ (Fin s → ↥(pass m d A)) := {
    toFun := fun w j => ⟨w.val j, mem_filter.mpr ⟨mem_univ _,(mem_filter.mp w.property).2 j⟩⟩
    invFun := fun f => ⟨fun j => (f j).val,
      mem_filter.mpr ⟨mem_univ _,fun j => (mem_filter.mp (f j).property).2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa using Fintype.card_congr E

def leaves (s : ℕ) := 4*s^5-6

theorem global_scale (hs : 2 ≤ s) :
    Fintype.card (Fin s × Node (leaves s)) = 4*s^6 ∧
    (2*s^2)^3 = 2 * Fintype.card (Fin s × Node (leaves s)) ∧
    0 < leaves s ∧ 2*s^5 ≤ leaves s := by
  have h := Nat.pow_le_pow_left hs 5
  rw [Fintype.card_prod,Fintype.card_fin,node_count,leaves,Nat.sub_add_cancel (by omega)]
  exact ⟨by ring,by ring,by omega,by omega⟩

theorem amplified (hs : 2 ≤ s) (ha : A ≤ s^5) :
    let m := leaves s
    let n := Fintype.card (Fin s × Node m)
    let d := 2*s^2
    let N := Fintype.card (Fin s → Experiment m d)
    n = 4*s^6 ∧ d^3 = 2*n ∧ 0 < N ∧
    (∀ π : Order m, ∀ c : Tape m d, actual π c) ∧
    4^s * (allPass s m d A).card ≤ 3^s * N := by
  obtain ⟨size,ds,hm,cap⟩ := global_scale hs
  have hd : 4 ≤ 2*s^2 := by nlinarith
  refine ⟨size,ds,?_,realized,?_⟩
  · rw [Fintype.card_fun]
    exact pow_pos (experiment_pos _ (by omega)) _
  rw [independent,Fintype.card_fun,Fintype.card_fin,← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left (local_cap hd hm (by omega)) _

theorem amplified_failure (C L M : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ M ≤ s ∧
      let m := leaves s
      let n := Fintype.card (Fin s × Node m)
      let d := 2*s^2
      let N := Fintype.card (Fin s → Experiment m d)
      n = 4*s^6 ∧ d^3 = 2*n ∧ 0 < N ∧
      (∀ π : Order m, ∀ c : Tape m d, actual π c) ∧
      4^s * (allPass s m d (C*(Nat.clog 2 n)^L*2*d^2)).card ≤ 3^s * N := by
  obtain ⟨s,hs,large,h⟩ := scales (C*2^L) L M
  refine ⟨s,hs,large,amplified hs ?_⟩
  rw [(global_scale hs).1]
  have lg : Nat.clog 2 (4*s^6) ≤ 2*Nat.clog 2 (4*s^3) := by
    apply Nat.clog_le_of_le_pow
    rw [mul_comm 2 (Nat.clog 2 (4*s^3)),pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (4*s^3)) 2)
    nlinarith [Nat.zero_le (s^6)]
  calc
    _ ≤ C*(2*Nat.clog 2 (4*s^3))^L*2*(2*s^2)^2 := by gcongr
    _ = (C*2^L * (Nat.clog 2 (4*s^3))^L * 2 * (2*s)^2)*s^2 := by rw [mul_pow]; ring
    _ ≤ _ := (Nat.mul_le_mul_right _ h).trans_eq (by ring)

end
end VFTEmulators.Online.Priority
