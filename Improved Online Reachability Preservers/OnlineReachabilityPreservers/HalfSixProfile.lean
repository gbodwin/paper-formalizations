import OnlineReachabilityPreservers.HalfSixSqrt
import OnlineReachabilityPreservers.ShortReturnSharedClipping

/-! A single cleaned output for all capped row masses within both budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p M K a b : ℕ}

/-- Compare against every indexed competitor, after capping individual
lengths at D and total mass at M. Both budgets may shrink. -/
def HalfSixProfile (n p M K : ℕ) : Prop :=
  ∀ a ≤ n, ∀ b ≤ p, ∀ rows : Fin b → List (Fin a), (∀ i, (rows i).Nodup) →
    HalfBridgeFree (Before rows) 6 → ∀ D : ℕ,
      let A := min M (∑ i, min D (rows i).length)
      A ≤ halfSixSqrtLoss D b A * K

private theorem cut_mass (rows : Fin b → List (Fin a)) (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (D M : ℕ) :
    ∃ cut : Fin b → List (Fin a), (∀ i, (cut i).Nodup) ∧ HalfBridgeFree (Before cut) 6 ∧
      (∀ i, (cut i).length ≤ D) ∧
      (∑ i, (cut i).length) = min M (∑ i, min D (rows i).length) := by
  let part (i) := (rows i).take D
  have below (i) : (part i).Sublist (rows i) := List.take_sublist ..
  let S := pieceIncidences part univ
  have total : S.card = ∑ i, min D (rows i).length := by
    rw [show S = pieceIncidences part univ from rfl,
      pieceIncidences_card (fun i => (below i).nodup (ss i))]
    simp [part]
  obtain ⟨T,sub,eq⟩ := exists_subset_card_eq (min_le_right M S.card)
  let cut := erasePieceIncidences part (S \ T)
  have inc (i) : (cut i).Sublist (part i) := erasePieceIncidences_sublist ..
  have full (i) := (inc i).trans (below i)
  have nd (i) := (full i).nodup (ss i)
  refine ⟨cut,nd,localOrderAdmissible_of_sublist (half := true) ss full free,?_,?_⟩
  · intro i
    exact (inc i).length_le.trans (by simp [part])
  · have actual : pieceIncidences cut univ = T := by
      unfold cut
      rw [pieceIncidences_erase]
      change S \ (S \ T) = T
      ext x
      simp only [mem_sdiff]
      exact ⟨fun h => by by_contra e; exact h.2 ⟨h.1,e⟩,fun h => ⟨sub h,fun e => e.2 h⟩⟩
    rw [← pieceIncidences_card nd univ,actual,eq,total]

private def realized (n p K : ℕ) : Prop :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
    (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
    (∑ i, (clean i).length) = K ∧ listOutputAverageCaps clean

/-- The same witness dominates all capped competitors, regardless of
the number of rows or the cap used for the comparison. -/
theorem halfSix_universal_profile (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧ listOutputAverageCaps clean ∧
      let H := ∑ i, (clean i).length
      max n p ≤ H ∧ H ≤ M ∧ HalfSixProfile n p M H := by
  classical
  let pool := (range (M+1)).filter (realized n p)
  have base : max n p ∈ pool := by
    obtain ⟨v,hv,q,hq,out,ss,ok,lo,hi,caps⟩ :=
      regularization_list_output_average_of_linear_mass_with_factor (k := 6) true hn hp
        (le_max_left n p) (le_max_right n p) (by simp : max n p ≤ 1*max n p)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),v,hv,q,hq,out,ss,ok,by omega,caps⟩
  let H := pool.max' ⟨_,base⟩
  obtain ⟨bound,v,hv,q,hq,out,ss,ok,eq,caps⟩ := mem_filter.mp (pool.max'_mem ⟨_,base⟩)
  refine ⟨v,hv,q,hq,out,ss,ok,caps,?_⟩
  rw [eq]
  refine ⟨le_max' pool _ base,Nat.le_of_lt_succ (mem_range.mp bound),?_⟩
  intro a ha b hb rows nd free D A
  by_cases zero : A = 0
  · exact zero.trans_le (Nat.zero_le _)
  obtain ⟨cut,good,allowed,cap,total⟩ := cut_mass rows nd free D M
  change (∑ i, (cut i).length) = A at total
  obtain ⟨u,hu,t,ht,clean,valid,legal,lower,upper,regular⟩ :=
    regularization_list_output_average_half_six_sqrt_log_capped cut good allowed
      ((Nat.pos_of_ne_zero zero).trans_eq total.symm) cap
  rw [total] at lower upper
  have within : A ≤ M := min_le_left ..
  exact lower.trans (Nat.mul_le_mul_left _ (le_max' pool _ (mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (upper.trans within)),u,hu.trans ha,t,ht.trans hb,
      clean,valid,legal,rfl,regular⟩)))

/-- Under the square budget condition p ≤ n² the same comparisons hold
with one distinct nonempty output, losing at most a factor of 18. -/
theorem halfSix_distinct_profile (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (capacity : p ≤ n^2) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      Function.Injective clean ∧ (∀ i, clean i ≠ []) ∧ (∀ i, (clean i).Nodup) ∧
      HalfBridgeFree (Before clean) 6 ∧ listOutputAverageCaps clean ∧
      let H := ∑ i, (clean i).length
      max n p ≤ 18*H ∧ H ≤ M ∧ HalfSixProfile n p M (18*H) := by
  obtain ⟨v,hv,q,hq,out,ss,ok,caps,base,ceiling,profile⟩ :=
    halfSix_universal_profile hn hp dense long
  obtain ⟨u,hu,s,hs,clean,dist,ne,nd,free,lower,upper,regular⟩ :=
    regularization_list_output_average_distinct_of_indexed_budget (k := 6) (half := true)
      (retention := 1) (by decide) hn hp ((le_max_left ..).trans base) ((le_max_right ..).trans base)
      capacity ⟨v,hv,q,hq,out,ss,ok,by simp,le_rfl,caps⟩
  rw [mul_one] at lower
  refine ⟨u,hu,s,hs,clean,dist,ne,nd,free,regular,base.trans lower,upper.trans ceiling,?_⟩
  exact fun a ha b hb rows simple legal D =>
    (profile a ha b hb rows simple legal D).trans (Nat.mul_le_mul_left _ lower)

end OnlineReachabilityPreservers
