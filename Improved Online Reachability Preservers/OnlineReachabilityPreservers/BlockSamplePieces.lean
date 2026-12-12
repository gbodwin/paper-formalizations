import OnlineReachabilityPreservers.BlockSampleChoice
import OnlineReachabilityPreservers.FullCapacityTrim

/-! Incidences surviving simultaneous selection of groups of path pieces. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.BlockSample
open Finset
variable {J C V : Type*} [LinearOrder J] [Fintype J] [LinearOrder V] [Fintype V]
  [DecidableEq C] {W r : ℕ}

def masked (paths : J → List V) (key : J → C) (bad : J × V → Finset C) (S : Finset C)
    (i : J) : List V :=
  (paths i).filter fun x => decide (key i ∈ S ∧ Disjoint S (bad (i,x)))

omit [LinearOrder J] [Fintype J] [LinearOrder V] [Fintype V] in
theorem mem_masked {paths : J → List V} {key : J → C} {bad : J × V → Finset C} {S : Finset C}
    {i : J} {x : V} :
    x ∈ masked paths key bad S i ↔ x ∈ paths i ∧ key i ∈ S ∧ Disjoint S (bad (i,x)) := by
  simp [masked]

omit [LinearOrder J] in
theorem sample_pieces [Fintype C] (paths : J → List V)
    (ss : ∀ i, (paths i).Nodup) (key : J → C) (bad : J × V → Finset C)
    (apart : ∀ a ∈ pieceIncidences paths univ, key a.1 ∉ bad a)
    (hr : 0<r) (few : 2*(∑ a ∈ pieceIncidences paths univ, (bad a).card) ≤
      r*∑ j, (paths j).length)
    (room : Fintype.card J * W ≤ 3*∑ j, (paths j).length) :
    ∃ S : Finset C, ∃ B : Finset J,
      (∑ j, (paths j).length) ≤ 8*r*(∑ j : B, (masked paths key bad S j.val).length) ∧
      Fintype.card B * W ≤ 8*(∑ j : B, (masked paths key bad S j.val).length) ∧
      (∑ j : B, (masked paths key bad S j.val).length) ≤ ∑ j, (paths j).length := by
  obtain ⟨S,pay⟩ := choose_groups hr (pieceIncidences paths univ) Prod.fst key bad apart
    (by rw [pieceIncidences_card ss]; exact few) (W := W) (by rw [pieceIncidences_card ss]; exact room)
  let B := univ.filter fun j => key j ∈ S
  let kept := masked paths key bad S
  have nd (j) : (kept j).Nodup := List.filter_sublist.nodup (ss j)
  have eq : ((pieceIncidences paths univ).filter fun a => key a.1 ∈ S ∧ Disjoint S (bad a)) =
      pieceIncidences kept B := by
    ext a
    simp only [mem_filter,mem_pieceIncidences,mem_univ,true_and,kept,mem_masked,B]
    tauto
  rw [eq,pieceIncidences_card nd,pieceIncidences_card ss] at pay
  have total : (∑ j : B, (kept j.val).length) = ∑ j ∈ B, (kept j).length :=
    sum_attach B (fun j => (kept j).length)
  refine ⟨S,B,?_,?_,?_⟩
  · rw [total]
    exact (Nat.le_add_right ..).trans pay
  · rw [total,Fintype.card_coe]
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [← mul_assoc r 8,mul_comm r 8]
    exact (Nat.le_add_left ..).trans pay
  rw [total]
  exact (sum_le_sum (fun j _ => (show (kept j).Sublist (paths j) from List.filter_sublist).length_le)).trans
    (sum_le_sum_of_subset (subset_univ _))

end OnlineReachabilityPreservers.BlockSample
