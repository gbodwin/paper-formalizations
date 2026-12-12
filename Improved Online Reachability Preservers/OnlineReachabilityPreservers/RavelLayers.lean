import OnlineReachabilityPreservers.RavelByShare

/-! Recompute all two-return requirements on the surviving rows. A
position survives only if a large matching, including every supporting
comparison on every other row, survives the preceding rounds. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Ravel
open Finset
variable {n p D r : ℕ} {rows : Fin p → List (Fin n)}

def total (rows : Fin p → List (Fin n)) := ∑ i, (rows i).length

noncomputable def strip (rows : Fin p → List (Fin n)) (D : ℕ) (i : Fin p) :=
  (rows i).filter fun x => decide (D < width rows (total rows / p) i x)

noncomputable def layer (rows : Fin p → List (Fin n)) (D : ℕ) : ℕ → Fin p → List (Fin n)
  | 0 => rows
  | t+1 => strip (layer rows D t) D

theorem layer_sub (rows : Fin p → List (Fin n)) (D r : ℕ) (i : Fin p) :
    (layer rows D r i).Sublist (rows i) := by
  induction r with
  | zero => exact List.Sublist.refl _
  | succ r ih => exact List.filter_sublist.trans ih

theorem strip_total (ss : ∀ i, (rows i).Nodup) (D : ℕ) :
    total (strip rows D) + (light rows (total rows / p) D).card = total rows := by
  have nd (i) : (strip rows D i).Nodup := List.filter_sublist.nodup (ss i)
  let U := pieceIncidences rows univ
  let S := light rows (total rows / p) D
  have sub : S ⊆ U := filter_subset ..
  have eq : pieceIncidences (strip rows D) univ = U \ S := by
    ext a
    simp [mem_pieceIncidences,U,S,light,strip]
    exact fun h => .inl h
  change total _ + S.card = _
  rw [show total (strip rows D) = (pieceIncidences (strip rows D) univ).card from
    (pieceIncidences_card nd univ).symm,eq,card_sdiff_add_card_eq_card sub]
  exact pieceIncidences_card ss univ

/-- Some round removes at least the average number removed per round. -/
theorem many_light (ss : ∀ i, (rows i).Nodup) (D r : ℕ) (pos : 0 < r) :
    ∃ j < r, let a := layer rows D j
             total rows ≤ total (layer rows D r) + r*(light a (total a / p) D).card := by
  let count (j : ℕ) := let a := layer rows D j
                      (light a (total a / p) D).card
  have sum (t : ℕ) : total rows = total (layer rows D t) + ∑ j ∈ range t, count j := by
    induction t with
    | zero => simp [layer]
    | succ t ih =>
      rw [sum_range_succ,ih,layer]
      have step := strip_total (rows := layer rows D t) (fun i => (layer_sub rows D t i).nodup (ss i)) D
      change _ + count t = _ at step
      omega
  obtain ⟨j,hj,best⟩ := exists_max_image (range r) count (nonempty_range_iff.mpr pos.ne')
  refine ⟨j,mem_range.mp hj,(sum r).trans_le (Nat.add_le_add_left ?_ _)⟩
  exact (sum_le_sum best).trans_eq (by simp [count])

end OnlineReachabilityPreservers.Ravel
