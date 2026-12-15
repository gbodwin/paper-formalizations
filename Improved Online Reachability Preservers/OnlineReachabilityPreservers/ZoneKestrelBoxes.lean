import OnlineReachabilityPreservers.ZoneKestrelQuota

/-! Restrict the input to a rectangle and keep both lists of labels. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Kestrel
open Finset SharedBins
variable {n p M k r q : ℕ} {half : Bool} {rows : Fin p → List (Fin n)}
  {C : Finset (Fin n)} {B : Finset (Fin p)}

def box (rows : Fin p → List (Fin n)) (C : Finset (Fin n)) (B : Finset (Fin p)) (i : Fin p) :=
  (rows i).filter fun v => decide (i ∈ B ∧ v ∈ C)

theorem boxPart (i) : (box rows C B i).Sublist (rows i) := List.filter_sublist

theorem column (v) :
    hits (box rows C B) v = if v ∈ C then hits rows v ∩ B else ∅ := by
  ext i
  by_cases m : v ∈ C <;> simp [hits,mem_occurrences,SharedBins.marks,box,m]

theorem row (i) : SharedBins.marks (box rows C B) i =
    if i ∈ B then SharedBins.marks rows i ∩ C else ∅ := by
  ext v
  by_cases m : i ∈ B <;> simp [SharedBins.marks,box,m]

theorem Failure.boxCost (h : Failure half n p k M rows)
    (rr : r = 1 ∨ r = 3) (qq : q = 1 ∨ q = 3)
    (deg : ∀ v ∈ C, (hits rows v).card ≤ r*(4*M/n))
    (len : ∀ i ∈ B, (SharedBins.marks rows i).card ≤ q*(4*M/p)) :
    (22-r-q)*(n*p*mass (box rows C B)) ≤ 5*(r*(p*M*C.card) + q*(n*M*B.card)) := by
  refine (h.sub boxPart).cost (C:=C) (B:=B)
    (fun v m => by rw [column,ite_eq_right m]) (fun i m => by rw [row,ite_eq_right m]) rr qq ?_ ?_
  · intro v
    rw [column]
    split
    · exact (card_le_card inter_subset_left).trans (deg v (by assumption))
    simp
  intro i
  rw [row]
  split
  · exact (card_le_card inter_subset_left).trans (len i (by assumption))
  simp

theorem columns (ss : ∀ i, (rows i).Nodup) :
    mass (box rows C B) = ∑ v ∈ C, (hits rows v ∩ B).card := by
  rw [← massHits (fun i => (boxPart i).nodup (ss i)),← sum_subset (subset_univ C)
    (f:=fun v => (hits (box rows C B) v).card) (fun v _ m => by rw [column,ite_eq_right m,card_empty])]
  exact sum_congr rfl fun v mv => by rw [column,ite_eq_left mv]

theorem rowsSum (ss : ∀ i, (rows i).Nodup) :
    mass (box rows C B) = ∑ i ∈ B, (SharedBins.marks rows i ∩ C).card := by
  have same (i) : (box rows C B i).length = (SharedBins.marks (box rows C B) i).card :=
    (List.toFinset_card_of_nodup ((boxPart i).nodup (ss i))).symm
  unfold mass
  simp_rw [same]
  rw [← sum_subset (subset_univ B) (f:=fun i => (SharedBins.marks (box rows C B) i).card)
    (fun i _ m => by rw [row,ite_eq_right m,card_empty])]
  exact sum_congr rfl fun i mi => by rw [row,ite_eq_left mi]

end OnlineReachabilityPreservers.Kestrel
