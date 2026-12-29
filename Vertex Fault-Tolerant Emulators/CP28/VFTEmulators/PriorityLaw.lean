import VFTEmulators.PriorityRun
namespace VFTEmulators.Online.Priority
open Finset Node Job _root_.VFTEmulators.Online.Min
noncomputable section
variable {m d A : ℕ}

def earlierB (m : ℕ) := univ.filter fun π : Order m => π b < π t

def flip (π : Order m) : Order m := (Equiv.swap b t).trans π

theorem flip_twice (π : Order m) : flip (flip π) = π := by
  apply Equiv.ext
  intro x
  simp [flip]

theorem half (m : ℕ) : 2 * (earlierB m).card = Fintype.card (Order m) := by
  let R := univ.filter fun π : Order m => ¬π b < π t
  have eq : (earlierB m).card = R.card := by
    apply card_bij' (fun π _ => flip π) (fun π _ => flip π)
    · intro π h
      have lt := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _,by simpa [flip] using lt.le⟩
    · intro π h
      have lt := lt_of_le_of_ne (le_of_not_gt (mem_filter.mp h).2)
        (π.injective.ne (by simp))
      exact mem_filter.mpr ⟨mem_univ _,by simpa [flip] using lt⟩
    · exact fun π _ => flip_twice π
    · exact fun π _ => flip_twice π
  rw [two_mul]
  calc
    _ = (earlierB m).card + R.card := congrArg _ eq
    _ = Fintype.card (Order m) := (card_filter_add_card_filter_not
      (s := univ) (fun π : Order m => π b < π t)).trans card_univ

abbrev Experiment (m d : ℕ) := Order m × Tape m d

open scoped Classical in
def failures (m d A : ℕ) :=
  univ.filter fun w : Experiment m d => ¬ (plan m).Good (ledger w.1 w.2) A

theorem event (m d A : ℕ) :
    failures m d A = earlierB m ×ˢ (univ \ goodTapes m d A) := by
  classical
  ext w
  rw [failures,mem_filter,mem_product,earlierB,mem_filter,mem_sdiff,success_iff]
  simp only [mem_univ,true_and,not_or,not_not]

/-- Count over all pairs of a uniform vertex ordering and a full independent tape. -/
theorem exact_law (m d A : ℕ) :
    2 * (failures m d A).card + Fintype.card (Order m) * (goodTapes m d A).card =
      Fintype.card (Experiment m d) := by
  rw [event,card_product,← mul_assoc,half,← mul_add,
    card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_prod]

theorem experiment_pos (m : ℕ) (hd : 0 < d) :
    0 < Fintype.card (Experiment m d) := by
  let : NeZero (d^2) := ⟨by positivity⟩
  exact Fintype.card_pos_iff.mpr ⟨Fintype.equivFin _,fun _ => 0⟩

/-- Failure probability is between (1 - 2/d²)/2 and 1/2. -/
theorem bounds (h : d^2 * (goodTapes m d A).card ≤ 2 * Fintype.card (Tape m d)) :
    (d^2 - 2) * Fintype.card (Experiment m d) ≤ 2*d^2*(failures m d A).card ∧
    2*(failures m d A).card ≤ Fintype.card (Experiment m d) := by
  have eq := exact_law m d A
  refine ⟨?_,by omega⟩
  have small : d^2 * (Fintype.card (Order m) * (goodTapes m d A).card) ≤
      2 * Fintype.card (Experiment m d) := by
    rw [Fintype.card_prod,mul_left_comm,mul_left_comm 2]
    exact Nat.mul_le_mul_left _ h
  rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
  calc
    _ = d^2*(2*(failures m d A).card + Fintype.card (Order m)*(goodTapes m d A).card) :=
      congrArg _ eq.symm
    _ ≤ _ := by rw [mul_add,mul_left_comm (d^2) 2,← mul_assoc]; exact Nat.add_le_add_left small _

end
end VFTEmulators.Online.Priority
