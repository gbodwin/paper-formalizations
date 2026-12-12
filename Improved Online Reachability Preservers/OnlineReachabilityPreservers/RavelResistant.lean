import OnlineReachabilityPreservers.RavelBundles
import OnlineReachabilityPreservers.RavelLocalOutput

/-! Iterate the row-disjoint matching test, requiring every comparison
in every certificate to survive the preceding round. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
open scoped Classical
variable {n p t D r : ℕ} {rows : Fin p → List (Fin n)}

noncomputable def resistant (rows : Fin p → List (Fin n)) (D r : ℕ) : ℕ → Fin p → List (Fin n)
  | 0 => rows
  | t+1 =>
    let a := resistant rows D r t
    fun i => (a i).filter fun x => decide (packed a (total a/p) D (r+1) i x)

theorem resistant_sub (rows : Fin p → List (Fin n)) (D r t : ℕ) (i : Fin p) :
    (resistant rows D r t i).Sublist (rows i) := by
  induction t with
  | zero => exact List.Sublist.refl _
  | succ t ih => exact List.filter_sublist.trans ih

def guards (D r : ℕ) := r*(8*(D+1))

theorem resistant_step (ss : ∀ i, (rows i).Nodup) (D r t : ℕ) :
    let a := resistant rows D r t
    total a ≤ total (resistant rows D r (t+1)) + (sheltered a Prod.fst (total a/p) (guards D r) D).card := by
  intro a
  let b := resistant rows D r (t+1)
  have before (i) := (resistant_sub rows D r t i).nodup (ss i)
  have after (i) := (resistant_sub rows D r (t+1) i).nodup (ss i)
  let S := sheltered a Prod.fst (total a/p) (guards D r) D
  have cover : pieceIncidences a univ ⊆ pieceIncidences b univ ∪ S := by
    intro z hz
    by_cases hit : z ∈ S
    · exact mem_union_right _ hit
    have hard : ¬ shielded a Prod.fst (total a/p) (guards D r) D z :=
      fun yes => hit (mem_filter.mpr ⟨hz,yes⟩)
    have cert : packed a (total a/p) D (r+1) z.1 z.2 := packed_of_unshielded hard le_rfl
    exact mem_union_left _ (mem_pieceIncidences.mpr
      ⟨mem_univ _,List.mem_filter.mpr ⟨(mem_pieceIncidences.mp hz).2,decide_eq_true cert⟩⟩)
  have h := (card_le_card cover).trans (card_union_le ..)
  rw [pieceIncidences_card before,pieceIncidences_card after] at h
  exact h

theorem resistant_batch (ss : ∀ i, (rows i).Nodup) (pos : 0 < t)
    (thin : 2*total (resistant rows D r t) ≤ total rows) :
    ∃ j < t, let a := resistant rows D r j
             total rows ≤ (2*t)*(sheltered a Prod.fst (total a/p) (guards D r) D).card := by
  let count (j : ℕ) := let a := resistant rows D r j
                      (sheltered a Prod.fst (total a/p) (guards D r) D).card
  have sum (u : ℕ) : total rows ≤ total (resistant rows D r u) + ∑ j ∈ range u, count j := by
    induction u with
    | zero => simp [resistant]
    | succ u ih =>
      rw [sum_range_succ]
      have step := resistant_step ss D r u
      change _ ≤ _ + count u at step
      omega
  obtain ⟨j,hj,best⟩ := exists_max_image (range t) count (nonempty_range_iff.mpr pos.ne')
  have le : (∑ u ∈ range t, count u) ≤ t*count j :=
    (sum_le_sum best).trans_eq (by simp)
  have bound := sum t
  refine ⟨j,mem_range.mp hj,?_⟩
  change total rows ≤ 2*t*count j
  rw [mul_assoc]
  omega

end OnlineReachabilityPreservers.Ravel
