import OnlineReachabilityPreservers.JointDiagonal

/-! A lower density of 3/19 for the same dyadic cleaning bands.
The constants in the band predicate are unchanged. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Joint
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {k : ℕ}

theorem account (half : Bool) (two : 2 ≤ k) (m : ℕ)
    (paths : Fin (2^m) → List (Fin (2^m))) (simple : ∀ i, (paths i).Nodup)
    (legal : localOrderAdmissible half k paths) :
    (∑ i, (paths i).length)^96 ≤ 2^(97*m+95*(diagonalCleaningBands half k m).card) := by
  classical
  induction m with
  | zero =>
    have size : (∑ i, (paths i).length) ≤ 1 := calc
      _ ≤ ∑ _i : Fin (2^0), 2^0 := by
        apply sum_le_sum
        intro i _
        rw [← List.toFinset_card_of_nodup (simple i)]
        simpa using card_le_univ (paths i).toFinset
      _ = _ := by simp
    exact (Nat.pow_le_pow_left size 96).trans (by rw [one_pow]; exact Nat.one_le_pow _ _ (by decide))
  | succ m ih =>
    obtain ⟨rows,ss,ok,top,_,_⟩ := localOrderExtremal_isDense (2^m) (2^m) k half
      (by positivity) (by positivity)
    have prev := ih rows ss ok
    have eq : 2^(m+1) = 2*2^m := pow_succ' _ _
    by_cases good : DiagonalCleaningBand half k (2^(m+1))
    · have cost : (diagonalCleaningBands half k (m+1)).card =
          (diagonalCleaningBands half k m).card + 1 := by
        have fresh : m+1 ∉ diagonalCleaningBands half k m := by simp [diagonalCleaningBands]
        have sets : diagonalCleaningBands half k (m+1) =
            insert (m+1) (diagonalCleaningBands half k m) := by
          unfold diagonalCleaningBands
          rw [range_add_one,filter_insert,ite_eq_left good]
        rw [sets,card_insert_of_notMem fresh]
      have upper := scaled_rectangle_mass_bound (by decide : 0 < 2) (by decide : 0 < 2)
        top eq.le eq.le paths simple legal
      apply (Nat.pow_le_pow_left upper 96).trans
      rw [mul_pow]
      apply (Nat.mul_le_mul_left _ prev).trans
      rw [show (2*2:ℕ)^96 = 2^192 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · have cost : (diagonalCleaningBands half k m).card ≤
          (diagonalCleaningBands half k (m+1)).card :=
        card_le_card (filter_subset_filter _ (range_mono (by omega)))
      have upper : 72*(∑ i, (paths i).length) ≤ 145*∑ i, (rows i).length := by
        by_contra! big
        exact good (diagonal two (by positivity) eq top paths simple legal big.le)
      apply (step upper).trans
      apply (Nat.mul_le_mul_left _ prev).trans
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Count all indices from zero through m, including both endpoints. -/
theorem frequency (half : Bool) (two : 2 ≤ k) (m : ℕ) :
    3*m ≤ 72+19*(diagonalCleaningBands half k m).card := by
  classical
  by_cases early : m < 18
  · omega
  let t := m/6
  let w := 2^t
  have pw : 8 ≤ w := Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold t; omega : 3 ≤ t)
  have scale : 0 < w^6 := by unfold w; positivity
  have dense : 8*w^6 ≤ w^7 := by
    rw [show w^7 = w*w^6 by ring]
    exact Nat.mul_le_mul_right _ pw
  have bound : (w^7)^6 ≤ 512*(w^6*w^6)^3*max (w^6) (w^6) := by
    rw [max_self]
    calc
      _ = 1*(w^6*w^6)^3*w^6 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨a,ha,b,hb,rows,_,valid,free,low,_,_⟩ :=
    exists_frozen_full_all_of_symmetric_density scale scale dense dense bound
  have legal : localOrderAdmissible half k rows := by
    have full : BridgeFree (Before rows) k := fun j _ => free j
    cases half
    · exact full
    · exact full.halfFree
  have eq : w^6 = 2^(6*t) := by unfold w; rw [← pow_mul,mul_comm]
  obtain ⟨out,ss,ok,total⟩ := exists_disjoint_copies_with_budgets (t := 1) rows
    (fun i => (valid i).2) legal (by rw [one_mul]; exact ha.trans_eq eq : 1*a ≤ 2^(6*t))
      (by rw [one_mul]; exact hb.trans_eq eq : 1*b ≤ 2^(6*t))
  rw [one_mul] at total
  rw [← total] at low
  have upper := account half two (6*t) out ss ok
  have exp : 2^(t*7*96) ≤ 2^(3*96+(97*(6*t)+95*(diagonalCleaningBands half k (6*t)).card)) := by
    rw [pow_add,pow_mul 2 3,pow_mul 2 (t*7),pow_mul 2 t]
    exact (Nat.pow_le_pow_left low 96).trans (by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ upper)
  have count := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp exp
  have mono : (diagonalCleaningBands half k (6*t)).card ≤ (diagonalCleaningBands half k m).card :=
    card_le_card (filter_subset_filter _ (range_mono (by unfold t; omega)))
  have rem : m ≤ 6*t+5 := by unfold t; omega
  omega

end OnlineReachabilityPreservers.Joint
