import OnlineReachabilityPreservers.PeelRates

/-! A tuple prescribing colors on at most s rows is seen in at least
a 2⁻ˢ fraction of all colorings. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ledger
open Finset
variable {I R T : Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype T]

def See (f : I → Fin 2) (A B : Finset I) : Prop :=
  (∀ i ∈ A, f i = 1) ∧ (∀ i ∈ B, f i = 0)

theorem mask_count (A B : T → Finset I) (key : T → R) (s : ℕ)
    (small : ∀ t, (A t ∪ B t).card ≤ s) (off : ∀ t, Disjoint (A t) (B t))
    (unique : ∀ f t u, See f (A t) (B t) → See f (A u) (B u) → key t = key u → t = u) :
    Fintype.card T ≤ 2^s * Fintype.card R := by
  classical
  let seen (f : I → Fin 2) := univ.filter fun t => See f (A t) (B t)
  have bound (f) : (seen f).card ≤ Fintype.card R := by
    have inj : Set.InjOn key (seen f) := fun t ht u hu =>
      unique f t u (mem_filter.mp ht).2 (mem_filter.mp hu).2
    rw [← card_image_of_injOn inj]
    exact card_le_univ _
  let N := Fintype.card (I → Fin 2)
  have pay (t) : N ≤ 2^s * ∑ f : I → Fin 2, if See f (A t) (B t) then 1 else 0 := by
    let U := A t ∪ B t
    let g (i : I) : Fin 2 := if i ∈ A t then 1 else 0
    have eq (f : I → Fin 2) : (∀ i ∈ U, f i ∈ ({g i} : Finset _)) ↔ See f (A t) (B t) := by
      simp only [mem_singleton]
      constructor
      · intro h
        refine ⟨fun i m => ?_,fun i m => ?_⟩
        · simpa [g,m] using h i (mem_union_left _ m)
        have no : i ∉ A t := fun a => disjoint_left.mp (off t) a m
        simpa [g,no] using h i (mem_union_right _ m)
      rintro ⟨l,r⟩ i hi
      by_cases m : i ∈ A t
      · simp [g,m,l i m]
      simp [g,m,r i ((mem_union.mp hi).resolve_left m)]
    have exactCount := Peel.selection_count (fun _ => 1) (fun i => {g i}) (fun _ => rfl) U
    simp only [eq,prod_const_one,one_mul] at exactCount
    exact exactCount.symm.trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (small t)))
  apply Nat.le_of_mul_le_mul_right _ (show 0<N from Fintype.card_pos)
  have sum := sum_le_sum (s := univ) fun t _ => pay t
  rw [sum_const,card_univ,smul_eq_mul,← mul_sum,sum_comm] at sum
  apply sum.trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [← card_filter]
  simpa [N,mul_comm] using sum_le_sum (s := univ) fun f _ => bound f

end OnlineReachabilityPreservers.Detour.Ledger
