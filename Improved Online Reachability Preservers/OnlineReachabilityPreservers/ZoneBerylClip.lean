import OnlineReachabilityPreservers.ZoneBerylReserve

/-! After setting aside the reserve, every remaining contact has T clear predecessors outside the family. -/

set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Beryl
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h D L : ℕ} {rows core : Fin p → List (Fin n)}
  {i j b : Fin p} {x y z w : Fin n} {l : List (Fin p)}
open scoped Classical
open Crest

structure Rich (rows mid : Fin p → List (Fin n)) (C : Finset (Fin p)) (T : ℕ) : Prop where
  sub : ∀ i, (mid i).Sublist (rows i)
  active : ∀ i z, z ∈ mid i → i ∉ C
  many : ∀ i z, z ∈ mid i → T ≤ (pool rows C z i).card

theorem clip (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) 6) (T : ℕ) :
    ∃ C mid, Rich rows mid C T ∧
      6*(∑ i, (rows i).length) ≤ 7*(∑ i, (mid i).length) + 42*(n*(2*T+1)) := by
  obtain ⟨C,_,ok⟩ := reserve rows T univ
  let mid (i) := (rows i).filter fun z => decide (i ∉ C ∧ T ≤ (pool rows C z i).card)
  have sub (i) : (mid i).Sublist (rows i) := List.filter_sublist
  have data {i z} (on : z ∈ mid i) : i ∉ C ∧ T ≤ (pool rows C z i).card :=
    of_decide_eq_true (List.mem_filter.mp on).2
  refine ⟨C,mid,⟨sub,fun _ _ a => (data a).1,fun _ _ a => (data a).2⟩,?_⟩
  have pay (i) : 6*(rows i).length ≤ 7*(mid i).length +
      (if i ∈ C then 42*(deficit rows C T i).card else 0) := by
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
    total.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 42 (by simpa using bill free C T :
      (∑ i ∈ univ.filter (· ∈ C), (deficit rows C T i).card) ≤ n*(2*T+1))))

end OnlineReachabilityPreservers.Detour.Beryl
