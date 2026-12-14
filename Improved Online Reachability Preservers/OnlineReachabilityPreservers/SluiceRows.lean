import OnlineReachabilityPreservers.SluiceDual
import OnlineReachabilityPreservers.SharedBinsOverlap

/-! Realize a selection on an induced incidence graph by deleting list
entries. No order on either the paths or their entries changes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Sluice
open Finset SharedBins
variable {n p b a H : ℕ} (rows : Fin p → List (Fin n)) (V : Finset (Fin n)) (I : Finset (Fin p))

def edges : Finset (Fin p × Fin n) :=
  univ.filter fun z => z.2 ∈ V ∧ z.1 ∈ I ∧ z.2 ∈ rows z.1

abbrev Test (b a H : ℕ) :=
  Cuts (fun e : ↥(edges rows V I) => e.val.2) (fun e => e.val.1) b a H

theorem trim (ss : ∀ j, (rows j).Nodup) (cuts : Test rows V I b a H) :
    ∃ cut, (∀ j, (cut j).Sublist (rows j)) ∧ H ≤ mass cut ∧
      (∀ x, x ∉ V → hits cut x = ∅) ∧ (∀ j, j ∉ I → SharedBins.marks cut j = ∅) ∧
      (∀ x, (hits cut x).card ≤ b) ∧ (∀ j, (SharedBins.marks cut j).card ≤ a) := by
  let E := edges rows V I
  let v := fun e : ↥E => e.val.2
  let i := fun e : ↥E => e.val.1
  obtain ⟨B,size,left,right⟩ := select v i cuts
  let Y := fun j => (B.filter fun e => i e = j).image v
  have ends (j x) (m : x ∈ Y j) : x ∈ V ∧ j ∈ I ∧ x ∈ rows j := by
    obtain ⟨e,me,rfl⟩ := mem_image.mp m
    obtain rfl := (mem_filter.mp me).2.symm
    exact (mem_filter.mp e.property).2
  let cut := fun j => (rows j).filter fun x => decide (x ∈ Y j)
  have sub (j) : (cut j).Sublist (rows j) := List.filter_sublist
  have eq (j) : SharedBins.marks cut j = Y j := by
    ext x
    simp only [SharedBins.marks,List.mem_toFinset,cut,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m => ⟨(ends j x m).2.2,m⟩⟩
  have count (j) : (SharedBins.marks cut j).card = (B.filter fun e => i e = j).card := by
    rw [eq]
    exact card_image_of_injOn (fun e he f hf h => Subtype.ext (Prod.ext
      ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) h))
  have total : mass cut = B.card := by
    rw [card_eq_sum_card_fiberwise (s := B) (t := univ) (f := i) (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun j _ =>
      (List.toFinset_card_of_nodup ((sub j).nodup (ss j))).symm.trans (count j)
  refine ⟨cut,sub,size.trans_eq total.symm,?_,?_,?_,fun j => (count j).trans_le (right j)⟩
  · intro x nope
    apply eq_empty_of_forall_notMem
    intro j m
    exact nope (ends j x ((eq j) ▸ mem_occurrences.mp m)).1
  · intro j nope
    rw [eq]
    exact eq_empty_of_forall_notMem fun x m => nope (ends j x m).2.1
  intro x
  have inc : hits cut x ⊆ (B.filter fun e => v e = x).image i := by
    intro j m
    have mark : x ∈ SharedBins.marks cut j := mem_occurrences.mp m
    rw [eq] at mark
    obtain ⟨e,me,ex⟩ := mem_image.mp mark
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨(mem_filter.mp me).1,ex⟩,(mem_filter.mp me).2⟩
  exact (card_le_card inc).trans (card_image_le.trans (left x))

end OnlineReachabilityPreservers.Sluice
