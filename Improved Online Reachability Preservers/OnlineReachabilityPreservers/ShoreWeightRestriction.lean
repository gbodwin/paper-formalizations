import OnlineReachabilityPreservers.ShoreWeightedExample

/-! When restricting the source does not create new within-block
comparisons, the numerical condition can only become harder to pass. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p W : ℕ} {src rows : Family n p}

theorem restriction (ss : ∀ i, (src i).Nodup) (part : ∀ i, (rows i).Sublist (src i))
    (keep : ∀ x t, opening rows W x t → opening src W x t) (c : Fin n → ℕ) (T : ℕ) :
    clipped rows W c T ≤ clipped src W c T ∧ capacity src c ≤ capacity rows c := by
  have lift {i x y} (h : Before rows i x y) : Before src i x y :=
    listBefore_of_sublist (ss i) (part i) h
  have tail (t : Fin p × Fin n) : tails rows t ⊆ tails src t := by
    intro z hz
    obtain ⟨j,ne,step⟩ := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_univ _,j,ne,lift step⟩
  have smaller (t) : charge rows W c t ≤ charge src W c t := by
    refine sum_le_sum fun x _ => ?_
    by_cases e : opening rows W x t
    · rw [ite_eq_left e,ite_eq_left (keep x t e)]
      exact Nat.mul_le_mul_left _ (card_le_card (tail t))
    rw [ite_eq_right e]
    exact Nat.zero_le _
  have dom : pieceIncidences rows univ ⊆ pieceIncidences src univ := by
    intro t hit
    exact mem_pieceIncidences.mpr ⟨mem_univ _,(part _).subset (mem_pieceIncidences.mp hit).2⟩
  constructor
  · unfold clipped
    exact (sum_le_sum (s:=pieceIncidences rows univ) fun t _ => min_le_min le_rfl
      (smaller t)).trans (sum_le_sum_of_subset_of_nonneg dom (fun _ _ _ => Nat.zero_le _))
  refine sum_le_sum fun x _ => Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (card_le_card ?_) n)
  intro z on
  rcases mem_insert.mp on with e|d
  · exact mem_insert.mpr (.inl e)
  obtain ⟨i,step⟩ := (mem_filter.mp d).2
  exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,i,lift step⟩))

namespace Example

theorem uniform_fails (s : Family 3 3) (part : ∀ i, (s i).Sublist (tri i))
    (a T r : ℕ) (pt : 0 < T) :
    r * clipped s (mass tri/3) (fun _ => a) T <
      mass tri*T + r * capacity s (fun _ => a) := by
  have ss i := (valid.2.1 i).2
  have localStep : ∀ i x y, Before tri i x y → block tri (mass tri/3) i x = block tri (mass tri/3) i y := by
    unfold SourceAudit.BeforeIn block
    decide
  have keep x t (e : opening s (mass tri/3) x t) : opening tri (mass tri/3) x t := by
    have h := listBefore_of_sublist (ss t.1) (part t.1) e.1
    exact ⟨h,localStep _ _ _ h⟩
  obtain ⟨lo,hi⟩ := restriction ss part keep (fun _ => a) T
  exact lt_of_le_of_lt (Nat.mul_le_mul_left r lo) ((separation.2 a T r pt).trans_le
    (Nat.add_le_add_left (Nat.mul_le_mul_left r hi) _))

end Example
end OnlineReachabilityPreservers.Shore
