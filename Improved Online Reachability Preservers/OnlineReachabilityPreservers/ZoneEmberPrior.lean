import OnlineReachabilityPreservers.ZoneBerylClip

/-! Choose a smaller reserve of earlier paths, with the cost charged to deficient incidences. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ember
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
variable {W M K T s : ℕ}

open scoped Classical
open Beryl

theorem prior (rows : Fin p → List (Fin n)) (T : ℕ) (A : Finset (Fin p)) :
    ∃ C ⊆ A, ∀ j ∈ A, j ∈ C ↔ (rows j).length ≤ 64*(deficit rows C T j).card := by
  refine Finset.strongInductionOn A ?_
  intro A ih
  by_cases hit : A.Nonempty
  · let i := A.max' hit
    have m : i ∈ A := max'_mem _ _
    obtain ⟨C,sub,ok⟩ := ih _ (erase_ssubset m)
    have inc := sub.trans (erase_subset _ _)
    by_cases add : (rows i).length ≤ 64*(deficit rows C T i).card
    · refine ⟨insert i C,insert_subset m inc,fun j on => ?_⟩
      rw [unchanged rows C T (show j ≤ i from le_max' _ _ on),mem_insert]
      by_cases eq : j = i
      · subst j
        simp [add]
      rw [or_iff_right eq,ok j (mem_erase.mpr ⟨eq,on⟩)]
    refine ⟨C,inc,fun j on => ?_⟩
    by_cases eq : j = i
    · subst j
      have off : i ∉ C := fun a => (mem_erase.mp (sub a)).1 rfl
      simp [off,add]
    exact ok j (mem_erase.mpr ⟨eq,on⟩)
  exact ⟨∅,empty_subset _,fun j on => (hit ⟨j,on⟩).elim⟩

theorem clip (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6) (T : ℕ) :
    ∃ C mid, Rich rows mid C T ∧
      63*(∑ i, (rows i).length) ≤ 64*(∑ i, (mid i).length) + 4032*(n*(2*T+1)) := by
  obtain ⟨C,_,ok⟩ := prior rows T univ
  let mid (i) := (rows i).filter fun z => decide (i ∉ C ∧ T ≤ (pool rows C z i).card)
  have sub (i) : (mid i).Sublist (rows i) := List.filter_sublist
  have data {i z} (on : z ∈ mid i) : i ∉ C ∧ T ≤ (pool rows C z i).card :=
    of_decide_eq_true (List.mem_filter.mp on).2
  refine ⟨C,mid,⟨sub,fun _ _ a => (data a).1,fun _ _ a => (data a).2⟩,?_⟩
  have pay (i) : 63*(rows i).length ≤ 64*(mid i).length +
      (if i ∈ C then 4032*(deficit rows C T i).card else 0) := by
    split
    · rename_i on
      have := (ok i (mem_univ _)).mp on
      omega
    rename_i out
    have low := lt_of_not_ge (mt (ok i (mem_univ _)).mpr out)
    have eq : (mid i).toFinset = (rows i).toFinset \ deficit rows C T i := by
      ext z
      simp [mid,deficit,out]
      grind
    have eqn := card_sdiff_add_card_eq_card (show deficit rows C T i ⊆ (rows i).toFinset from
      filter_subset _ _)
    rw [← eq,List.toFinset_card_of_nodup ((sub i).nodup (ss i)),List.toFinset_card_of_nodup (ss i)] at eqn
    omega
  have total := sum_le_sum (s := univ) (fun i _ => pay i)
  rw [sum_add_distrib,← sum_filter,← mul_sum,← mul_sum,← mul_sum] at total
  simpa only [filter_mem_eq_inter,univ_inter] using
    total.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 4032 (by simpa using bill free C T :
      (∑ i ∈ univ.filter (· ∈ C), (deficit rows C T i).card) ≤ n*(2*T+1))))

end OnlineReachabilityPreservers.Detour.Ember
