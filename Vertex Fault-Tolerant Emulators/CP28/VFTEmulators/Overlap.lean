import VFTEmulators.LiveAudit

namespace VFTEmulators.Record
open Finset
noncomputable section
variable {I P : Type} [DecidableEq I] {T : ℕ}

/-- Weighted codegree bound on sets of position labels. -/
def Spread (w : I → ℕ) (T : ℕ) (F : Finset P) (s : P → Finset I) :=
  ∀ p ∈ F, ∀ a ⊆ s p, T^a.card * (∏ i ∈ a, w i) *
    (F.filter fun q => a ⊆ s q).card ≤ 2*F.card

theorem binom {j : ℕ} (h : 3*j ≤ T) (ht : 0 < T) :
    2*(1+T)^j ≤ 3*T^j := by
  have small : (1+T)^j * (T-j) ≤ T^j*T := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,pow_succ,mul_assoc]
      have one : (1+T)*(T-(j+1)) ≤ (T-j)*T := by
        have eq : T-j = (T-(j+1))+1 := by omega
        rw [eq]; nlinarith [Nat.sub_le T (j+1)]
      exact (Nat.mul_le_mul_left _ one).trans (by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right T (ih (by omega)))
  apply Nat.le_of_mul_le_mul_right _ ht
  nlinarith [Nat.mul_le_mul_left ((1+T)^j) (show 2*T ≤ 3*(T-j) by omega)]

omit [DecidableEq I] in
theorem prod_le {a : Finset I} {f g : I → ℕ} (h : ∀ i ∈ a, f i ≤ g i) :
    ∏ i ∈ a, f i ≤ ∏ i ∈ a, g i := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact Nat.mul_le_mul (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem overlap {w : I → ℕ} {F : Finset P} {s : P → Finset I}
    (cap : Spread w T F s) (ht : 0 < T)
    {p : P} (hp : p ∈ F) (len : 3*(s p).card ≤ T) :
    (∑ q ∈ F, ∏ i ∈ s p ∩ s q, w i) ≤ 3*F.card := by
  let val (q : P) (i : I) := if i ∈ s q then w i else 0
  have row (q : P) : (∏ i ∈ s p ∩ s q, w i) ≤
      ∑ a ∈ (s p).powerset, if a ⊆ s q then ∏ i ∈ a, w i else 0 := by
    calc
      _ ≤ ∏ i ∈ s p, (1+val q i) := by
        rw [← prod_ite_mem]
        apply prod_le
        intro i _
        unfold val
        split <;> omega
      _ = _ := by
        rw [prod_one_add]
        apply sum_congr rfl
        intro a _
        by_cases sub : a ⊆ s q
        · rw [ite_eq_left sub]
          exact prod_congr rfl fun i hi => ite_eq_left (sub hi)
        obtain ⟨i,hi,no⟩ := not_subset.mp sub
        rw [ite_eq_right (show ¬ a ⊆ s q from fun h => no (h hi))]
        exact prod_eq_zero hi (ite_eq_right no)
  refine (sum_le_sum (fun q _ => row q)).trans ?_
  rw [sum_comm]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos ht (s p).card)
  rw [mul_sum]
  calc
    _ ≤ ∑ a ∈ (s p).powerset, (∏ _ ∈ a, (1:ℕ)) *
        (∏ _ ∈ s p \ a, T) * (2*F.card) := by
      apply sum_le_sum
      intro a ha
      have sub := mem_powerset.mp ha
      rw [← sum_filter,sum_const,smul_eq_mul,prod_const_one,one_mul,prod_const,
        card_sdiff_of_subset sub]
      have h := Nat.mul_le_mul_left (T^((s p).card-a.card)) (cap p hp a sub)
      rw [← mul_assoc,← mul_assoc,← pow_add,Nat.sub_add_cancel (card_le_card sub)] at h
      convert h using 1
      ring
    _ ≤ _ := by
      rw [← sum_mul,← prod_add (fun _ : I => 1) (fun _ => T),prod_const]
      nlinarith [Nat.mul_le_mul_right F.card (binom len ht)]

end
end VFTEmulators.Record
