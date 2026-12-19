import OnlineReachabilityPreservers.Basic

/-! A largest class of incidences. The color at a vertex can depend
on the path containing it. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset

theorem largest_class {n p : ℕ} (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) {C : Type} [Fintype C] [Nonempty C]
    (color : Fin p → Fin n → C) :
    ∃ out : Fin p → List (Fin n), (∀ i, (out i).Sublist (rows i)) ∧
      (∑ i, (rows i).length) ≤ Fintype.card C * ∑ i, (out i).length ∧
      ∀ i, ∀ x ∈ out i, ∀ y ∈ out i, color i x = color i y := by
  classical
  let A (d : C) (i) := (rows i).filter fun x => decide (color i x = d)
  have sub (d i) : (A d i).Sublist (rows i) := List.filter_sublist
  have per (i) : (rows i).length = ∑ d : C, (A d i).length := by
    rw [← List.toFinset_card_of_nodup (ss i),card_eq_sum_card_fiberwise (f := color i)
      (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun d _ => ?_
    rw [← List.toFinset_card_of_nodup ((sub d i).nodup (ss i))]
    congr 1
    ext x
    simp [A]
  obtain ⟨d,_,top⟩ := exists_max_image univ (fun d => ∑ i, (A d i).length) univ_nonempty
  refine ⟨A d,sub d,?_,?_⟩
  · simp_rw [per]
    rw [sum_comm]
    simpa only [sum_const,card_univ,smul_eq_mul] using
      sum_le_sum (s := univ) (g := fun _ => ∑ i, (A d i).length) top
  intro i x hx y hy
  have same {u} (on : u ∈ A d i) : color i u = d := of_decide_eq_true (List.mem_filter.mp on).2
  exact (same hx).trans (same hy).symm

end OnlineReachabilityPreservers.Shore
