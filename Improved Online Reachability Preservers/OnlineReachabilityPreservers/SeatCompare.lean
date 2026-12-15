import OnlineReachabilityPreservers.SeatClean

/-! Compare the exact packing price with the two previous tests. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Seat
open Finset River
variable {n p W M : ℕ} {rows : Fin p → List (Fin n)} {k : Fin n → ℕ}

theorem Loss.overlap_le (pay : Loss rows W k) :
    (∑ x, k x) ≤ overlap rows W := by
  classical
  let S (x) := (column rows W x).filter fun i => ¬Landing rows W x i
  have ok : Selection rows W S := by
    intro x
    refine ⟨filter_subset ..,?_⟩
    intro i hi j hj e
    exact (mem_filter.mp hj).2 (e.landing (mem_filter.mp hi).1)
  have eq : overlap rows W + (∑ x, (S x).card) = tally rows W := by
    unfold overlap tally
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => card_filter_add_card_filter_not ..
  have := bound ok pay
  omega

theorem Loss.pairs (pay : Loss rows W k) :
    ∃ (a : Fin n → Finset (Fin p)) (f : Fin n → Fin p → Fin p),
      (∀ x, Matching (DoubleTurn rows W x) (column rows W x) (a x) (f x)) ∧
      (∑ x, k x) ≤ 2*∑ x, (a x).card := by
  choose a f m S sub ge ok using
    fun x => match_or_keep (DoubleTurn rows W x) (column rows W x)
  have valid : Selection rows W S := by
    intro x
    refine ⟨sub x,fun i hi j hj => ?_⟩
    by_cases e : j = i
    · subst j
      exact off _ (sub x hi)
    exact ok x i hi j hj e
  refine ⟨a,f,m,?_⟩
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have := (pay x).bound (single rows W x) (sub x) (valid x).2
  have := ge x
  omega

theorem small_of_pairs (h : FewDouble rows M) : Small rows M := by
  intro k charge
  obtain ⟨a,f,yes,lim⟩ := charge.pairs
  have := h a f yes
  omega

theorem small_of_overlap (h : 60*overlap rows (4*M/p) ≤ M) : Small rows M :=
  fun _ pay => (Nat.mul_le_mul_left 60 pay.overlap_le).trans h

end OnlineReachabilityPreservers.Seat
