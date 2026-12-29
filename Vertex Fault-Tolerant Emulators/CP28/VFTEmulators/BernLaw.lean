import VFTEmulators.CheckpointTwentyThree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace VFTEmulators.Bern
open Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000

variable {α : Type} [DecidableEq α] {S T : Finset α} {p : ℝ}
def mass (S : Finset α) (p : ℝ) (A : Finset α) :=
  (∏ _i ∈ A, p) * ∏ _i ∈ S \ A, (1-p)
def prob (S : Finset α) (p : ℝ) (P : Finset α → Prop) :=
  ∑ A ∈ S.powerset, if P A then mass S p A else 0
theorem total (S : Finset α) (p : ℝ) : prob S p (fun _ => True) = 1 := by
  simpa [prob,mass] using (Finset.prod_add (fun _ : α => p) (fun _ => 1-p) S).symm
theorem nonneg (S A : Finset α) (hp : 0 ≤ p) (lp : p ≤ 1) : 0 ≤ mass S p A :=
  mul_nonneg (prod_nonneg fun _ _ => hp) (prod_nonneg fun _ _ => sub_nonneg.mpr lp)
theorem avoids (sub : T ⊆ S) (p : ℝ) :
    prob S p (fun A => Disjoint A T) = (1-p)^T.card := by
  let w := fun i => if i ∈ T then (0 : ℝ) else p
  have h : (∏ i ∈ S, (w i + (1-p))) = (1-p)^T.card := by
    have eq : ∀ i, w i + (1-p) = if i ∈ T then 1-p else 1 := by
      intro i;unfold w;split <;> ring
    simp_rw [eq]
    rw [← prod_filter,show S.filter (· ∈ T) = T by ext i;simp;exact fun a => sub a,prod_const]
  rw [Finset.prod_add w (fun _ => 1-p) S] at h
  apply Eq.trans _ h
  unfold prob
  apply sum_congr rfl
  intro A _
  by_cases e : Disjoint A T
  · rw [ite_eq_left e,mass]
    congr 1
    exact prod_congr rfl (fun i m => (ite_eq_right (disjoint_left.mp e m)).symm)
  obtain ⟨i,ma,mt⟩ := not_disjoint_iff.mp e
  have z : ∏ j ∈ A, w j = 0 := prod_eq_zero ma (by simp [w,mt])
  rw [ite_eq_right e,z,zero_mul]

theorem hitBound (hp : 0 ≤ p) (lp : p ≤ 1) (sub : T ⊆ S)
    {P : Finset α → Prop} (must : ∀ A, P A → ¬Disjoint A T) :
    prob S p P ≤ T.card*p := by
  have e : prob S p P + prob S p (fun A => Disjoint A T) ≤ prob S p (fun _ => True) := by
    unfold prob;rw [← sum_add_distrib]
    apply sum_le_sum
    intro A _
    by_cases h : P A
    · simp [h,must A h]
    by_cases b : Disjoint A T
    · simp [h,b]
    simpa [h,b] using nonneg S A hp lp
  rw [avoids sub,total] at e
  have l (n : ℕ) : 1 ≤ (1-p)^n + n*p := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      nlinarith only [mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr lp),
        mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg p)]
  linarith only [e,l T.card]

end
end VFTEmulators.Bern
