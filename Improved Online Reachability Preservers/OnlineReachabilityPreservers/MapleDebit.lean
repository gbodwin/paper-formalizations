import OnlineReachabilityPreservers.MaplePack

/-! Pay for each saturated subset only from the supports that use it. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Maple
open Finset Birch Larch
local notation "Before" => SourceAudit.BeforeIn
variable {V : Type*} [DecidableEq V] {U : Finset V} {F P : Finset (Finset V)}
variable {tags : Finset V → Finset (Finset V)} {q d b m D C : ℕ}

def heavy (tags : Finset V → Finset (Finset V)) (P : Finset (Finset V)) (U : Finset V)
    (C : ℕ) := U.powerset.filter fun s => C ≤ (uses tags P s).card

def charged (tags : Finset V → Finset (Finset V)) (P H : Finset (Finset V)) :=
  P.filter fun e => (H ∩ tags e).Nonempty

variable {H : Finset (Finset V)}

theorem bill (tags : Finset V → Finset (Finset V)) (P H : Finset (Finset V)) :
    (∑ s ∈ H, (uses tags P s).card * s.card) =
      ∑ e ∈ charged tags P H, ∑ s ∈ H ∩ tags e, s.card := by
  calc
    _ = ∑ s ∈ H, ∑ e ∈ P, if s ∈ tags e then s.card else 0 := by
      apply sum_congr rfl
      intro s _
      rw [← sum_filter,sum_const,smul_eq_mul]; rfl
    _ = ∑ e ∈ P, ∑ s ∈ H ∩ tags e, s.card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← sum_filter,filter_mem_eq_inter]
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro e m off
      have h := not_nonempty_iff_eq_empty.mp (fun hit => off (mem_filter.mpr ⟨m,hit⟩))
      rw [h,sum_empty]

theorem paid (pc : 0 < C) (cost : ∀ e ∈ P, ∑ s ∈ tags e, s.card ≤ b*C)
    (sat : ∀ s ∈ H, C ≤ (uses tags P s).card) :
    ∑ s ∈ H, s.card ≤ (charged tags P H).card * b := by
  apply Nat.le_of_mul_le_mul_left _ pc
  rw [mul_sum]
  calc
    _ ≤ ∑ s ∈ H, (uses tags P s).card * s.card :=
      sum_le_sum fun s m => Nat.mul_le_mul_right _ (sat s m)
    _ = _ := bill tags P H
    _ ≤ ∑ _e ∈ charged tags P H, b*C := by
      apply sum_le_sum
      intro e m
      exact (sum_le_sum_of_subset (inter_subset_right (s₁ := H) (s₂ := tags e))).trans
        (cost e (mem_filter.mp m).1)
    _ = _ := by rw [sum_const,smul_eq_mul]; ring

theorem compress (pc : 0 < C) (size : ∀ e ∈ P, e.card ≤ b)
    (cost : ∀ e ∈ P, ∑ s ∈ tags e, s.card ≤ b*C)
    (sat : ∀ s ∈ H, C ≤ (uses tags P s).card) :
    ∑ s ∈ H ∪ (P \ charged tags P H), s.card ≤ P.card * b := by
  let R := P \ charged tags P H
  have small : (∑ s ∈ R, s.card) ≤ R.card * b := by
    simpa only [sum_const,smul_eq_mul] using
      (sum_le_sum (s := R) (f := Finset.card) (g := fun _ => b)
        (fun e m => size _ (mem_sdiff.mp m).1))
  have union : (∑ s ∈ H ∪ R, s.card) + (∑ s ∈ H ∩ R, s.card) = (∑ s ∈ H, s.card) + ∑ s ∈ R, s.card := sum_union_inter
  have split : (charged tags P H).card + R.card = P.card := by
    rw [add_comm,card_sdiff_add_card_eq_card (show charged tags P H ⊆ P from filter_subset _ _)]
  refine (Nat.le.intro union).trans ((Nat.add_le_add (paid pc cost sat) small).trans_eq ?_)
  rw [← add_mul,split]

end OnlineReachabilityPreservers.Maple
